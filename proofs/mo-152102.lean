import OMAStatements.S_mo_152102

-- Credit: @UlteriorAI
/-!
# A hyperbolic counterexample to the longest inscribed ellipse bound

For small positive `e` the cap `0 ≤ y ≤ 1, x² ≤ y(y+e)` in coordinates
`(x,10y)` contains two hyperbola arcs whose length exceeds every inscribed
ellipse perimeter. The enclosing triangle bounds the minor semiaxis of any
competitive ellipse by a constant times `e`. The corresponding perimeter
excess over twice the major-axis diameter is then of smaller order than `e`.

Boris Bukh posed the problem and suggested a conic cap. The MathOverflow
answer by jacob develops the tall-parabola heuristic.
https://mathoverflow.net/questions/152102/what-is-the-longest-algebraic-curve
-/

open MeasureTheory Set
open scoped ENNReal

namespace Mo152102

open OMA.S_mo_152102

/-- A chord length is bounded by the Hausdorff length of any preconnected set
containing its endpoints. -/
theorem edist_le_length_of_isPreconnected (s : Set Plane) (hs : IsPreconnected s)
    {a b : Plane} (ha : a ∈ s) (hb : b ∈ s) : edist a b ≤ μH[1] s := by
  have hl : LipschitzWith 1 (fun x : Plane => dist x a) :=
    LipschitzWith.dist_left a
  have hi : Icc (0 : ℝ) (dist b a) ⊆ (fun x : Plane => dist x a) '' s := by
    have hp := hs.image (fun x : Plane => dist x a) hl.continuous.continuousOn
    exact hp.ordConnected.out (by simpa using mem_image_of_mem (fun x : Plane => dist x a) ha)
      (mem_image_of_mem _ hb)
  have hm := hl.hausdorffMeasure_image_le (d := 1) (by norm_num) s
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hm
  calc
    edist a b = μH[1] (Icc (0 : ℝ) (dist b a)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, edist_dist, dist_comm a b]
    _ ≤ μH[1] ((fun x : Plane => dist x a) '' s) := measure_mono hi
    _ ≤ μH[1] s := hm

end Mo152102

open MeasureTheory Set
open scoped ENNReal

namespace Mo152102

open OMA.S_mo_152102

noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] theorem pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_y (x y : ℝ) : pt x y 1 = y := rfl

theorem norm_sq_pt (x y : ℝ) : ‖pt x y‖^2 = x^2 + y^2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem continuous_pt : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem continuous_coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).continuous

/-- The body used for the hyperbolic counterexample. Coordinates are (x,z), with z=10y. -/
noncomputable def hyperbolicCap (e : ℝ) : Set Plane :=
  {p | 0 ≤ p 1 / 10 ∧ p 1 / 10 ≤ 1 ∧ (p 0)^2 ≤ (p 1 / 10) * (p 1 / 10 + e)}

theorem mem_hyperbolicCap_iff {e : ℝ} (he : 0 ≤ e) (p : Plane) :
    p ∈ hyperbolicCap e ↔ (0 ≤ p 1 / 10 ∧ p 1 / 10 ≤ 1 ∧
      ‖pt (p 0) (e/2)‖ ≤ p 1 / 10 + e/2) := by
  change (_ ∧ _ ∧ _) ↔ _
  apply and_congr_right
  intro h0
  apply and_congr_right
  intro _
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_sq_pt]
  constructor <;> intro h <;> nlinarith only [h]

theorem hyperbolicCap_convex {e : ℝ} (he : 0 ≤ e) : Convex ℝ (hyperbolicCap e) := by
  intro p hp q hq a b ha hb hab
  rw [mem_hyperbolicCap_iff he] at hp hq ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hp₀, hp₁, hp₂⟩ := hp
  obtain ⟨hq₀, hq₁, hq₂⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [mul_nonneg ha hp₀, mul_nonneg hb hq₀]
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hp₁),
      mul_nonneg hb (sub_nonneg.mpr hq₁), hab]
  · have hpq : pt (a * p 0 + b * q 0) (e / 2)
        = a • pt (p 0) (e / 2) + b • pt (q 0) (e / 2) := by
      ext i
      fin_cases i
      · rfl
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith only [congrArg (· * (e/2)) hab]
    rw [hpq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
    nlinarith only [mul_le_mul_of_nonneg_left hp₂ ha,
      mul_le_mul_of_nonneg_left hq₂ hb, congrArg (· * (e/2)) hab]

theorem hyperbolicCap_isConvexBody {e : ℝ} (he : 0 ≤ e) (hle : e ≤ 1) :
    IsConvexBody (hyperbolicCap e) := by
  let y : Plane → ℝ := fun p => p 1 / 10
  have hy : Continuous y := (continuous_coord 1).div_const _
  have hx : Continuous (fun p : Plane => p 0) := continuous_coord 0
  have hc : IsClosed (hyperbolicCap e) := by
    exact (isClosed_le continuous_const hy).inter ((isClosed_le hy continuous_const).inter
      (isClosed_le (hx.pow 2) (hy.mul (hy.add_const e))))
  refine ⟨hyperbolicCap_convex he, (isCompact_closedBall 0 11).of_isClosed_subset hc ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hp₀, hp₁, hp₂⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : p 1 ≤ 10 := by linarith
    have h2 : 0 ≤ p 1 := by linarith
    nlinarith only [hp₂, mul_nonneg h2 (sub_nonneg.mpr h1), mul_nonneg hp₀ (sub_nonneg.mpr hp₁),
      mul_nonneg hp₀ (sub_nonneg.mpr hle), hp₁]
  · let u : Set Plane := {p | 0 < y p ∧ y p < 1 ∧ (p 0)^2 < y p * (y p + e)}
    have hu : IsOpen u := (isOpen_lt continuous_const hy).inter ((isOpen_lt hy continuous_const).inter
      (isOpen_lt (hx.pow 2) (hy.mul (hy.add_const e))))
    have hsub : u ⊆ hyperbolicCap e := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    refine ⟨pt 0 5, interior_maximal hsub hu ?_⟩
    change (0 : ℝ) < 5 / 10 ∧ 5 / 10 < 1 ∧ 0^2 < 5 / 10 * (5 / 10 + e)
    constructor
    · norm_num
    · constructor
      · norm_num
      · nlinarith only [he]

open MvPolynomial in
noncomputable def hyperbolaPolynomial (e : ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 - (C (1/100 : ℝ) * X 1 ^ 2 + C (e/10) * X 1)

open MvPolynomial in
theorem hyperbolaPolynomial_degree (e : ℝ) : (hyperbolaPolynomial e).totalDegree = 2 := by
  unfold hyperbolaPolynomial
  apply le_antisymm
  · apply (totalDegree_sub _ _).trans
    rw [totalDegree_X_pow]
    apply max_le (by rfl)
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow, zero_add])
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add]; decide)
  · by_contra! h
    have hz := coeff_eq_zero_of_totalDegree_lt (d := Finsupp.single (0 : Fin 2) 2)
      (f := X 0 ^ 2 - (C (1/100 : ℝ) * X 1 ^ 2 + C (e/10) * X 1))
      (by simpa using h)
    rw [coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul] at hz
    rw [X_pow_eq_monomial, X_pow_eq_monomial, X] at hz
    classical
    have h01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := by
      intro h
      have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      simp at this
    have h02 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by
      intro h
      have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      simp at this
    simp [coeff_monomial, Ne.symm h01, Ne.symm h02] at hz

theorem mem_hyperbola_zero_iff (e : ℝ) (p : Plane) :
    p ∈ zeroSet (hyperbolaPolynomial e) ↔ (p 0)^2 = (p 1 / 10) * (p 1 / 10 + e) := by
  change MvPolynomial.eval (fun i => p i) (hyperbolaPolynomial e) = 0 ↔ _
  simp [hyperbolaPolynomial]
  constructor <;> intro h <;> linarith only [h]


theorem dist_sq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

noncomputable def hyperbolaChord (e : ℝ) : ℝ := Real.sqrt (101+e)

/-- All point pairs in the cap are separated by at most the long chord plus
an explicit error linear in the rounding parameter. -/
theorem hyperbolicCap_dist_le {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    {p q : Plane} (hp : p ∈ hyperbolicCap e) (hq : q ∈ hyperbolicCap e) :
    dist p q ≤ hyperbolaChord e + e / 950 := by
  wlog hqp : q 1 ≤ p 1 generalizing p q
  · rw [dist_comm]
    exact this hq hp (le_of_not_ge hqp)
  let y : ℝ := q 1 / 10
  let F : ℝ := Real.sqrt (1+e)
  let f : ℝ := Real.sqrt (y*(y+e))
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hy0, hy1, hq2⟩ := hq
  change 0 ≤ y at hy0
  change y ≤ 1 at hy1
  change (q 0)^2 ≤ y*(y+e) at hq2
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hf0 : 0 ≤ f := Real.sqrt_nonneg _
  have hF2 : F^2 = 1+e := Real.sq_sqrt (by linarith)
  have hf2 : f^2 = y*(y+e) := Real.sq_sqrt (by positivity)
  have hxq : |q 0| ≤ f := by
    rw [← sq_le_sq₀ (abs_nonneg _) hf0, sq_abs, hf2]
    exact hq2
  have hxp : |p 0| ≤ F := by
    rw [← sq_le_sq₀ (abs_nonneg _) hF0, sq_abs, hF2]
    nlinarith only [hp2, mul_nonneg hp0 (sub_nonneg.mpr hp1),
      mul_nonneg he (sub_nonneg.mpr hp1), hp1]
  have hx : (p 0 - q 0)^2 ≤ (F+f)^2 := by
    have h := (abs_sub _ _).trans (add_le_add hxp hxq)
    nlinarith only [sq_abs (p 0 - q 0),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ F + f + |p 0 - q 0| by positivity)]
  have hz : (p 1 - q 1)^2 ≤ (10*(1-y))^2 := by
    gcongr
    · dsimp [y]
      linarith
  have hFle : F ≤ 3/2 := by
    by_contra! h
    nlinarith only [hF2, h, hF0, he', sq_nonneg (F-3/2)]
  let t := Real.sqrt (e*y)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = e*y := Real.sq_sqrt (by positivity)
  have hf_le : f ≤ y+t := by
    rw [← sq_le_sq₀ hf0 (by positivity)]
    nlinarith only [hf2, ht2, mul_nonneg hy0 ht0]
  have hd0 : 10 ≤ hyperbolaChord e := by
    unfold hyperbolaChord
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 10) (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have hd2 : hyperbolaChord e ^ 2 = 101+e := Real.sq_sqrt (by linarith)
  have hterm : 2*F*f ≤ 2*F*(y+t) :=
    mul_le_mul_of_nonneg_left hf_le (by positivity)
  have hdist : dist p q ^ 2 ≤ hyperbolaChord e ^ 2 + F^2*e/95 := by
    rw [dist_sq_coords]
    have hcomp : 2*F*t - 95*y ≤ F^2 * e / 95 := by
      by_cases he0 : e = 0
      · have : t = 0 := by simp [t, he0]
        simp only [he0, this, mul_zero, zero_div, zero_sub]
        linarith
      · have hepos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
        apply (le_of_mul_le_mul_left ?_ hepos)
        nlinarith only [sq_nonneg (95*t-F*e), ht2,
          congrArg (· * (95^2 : ℝ)) ht2]
    have hcoef : (2*F+e+1)*y ≤ 5*y := by gcongr; linarith
    nlinarith only [hx, hz, hF2, hf2, hterm, hcomp, hcoef, hd2,
      mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  rw [← sq_le_sq₀ dist_nonneg (by linarith)]
  have hFε := mul_le_mul_of_nonneg_right (show F^2 ≤ 2 by linarith) he
  have hDε := mul_le_mul_of_nonneg_right hd0 he
  nlinarith only [hdist, hFε, hDε, sq_nonneg (e/950)]

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable def hyperbolaArc (e s y : ℝ) : Plane :=
  pt (s * Real.sqrt (y*(y+e))) (10*y)

theorem continuous_hyperbolaArc (e s : ℝ) : Continuous (hyperbolaArc e s) :=
  continuous_pt.comp <| (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_id.mul (continuous_id.add_const e)))).prodMk (continuous_const.mul continuous_id)

theorem hyperbolaArc_subset {e s : ℝ} (he : 0 ≤ e) (hs : s^2 = 1) :
    hyperbolaArc e s '' Icc 0 1 ⊆ zeroSet (hyperbolaPolynomial e) ∩ hyperbolicCap e := by
  rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  have hrs : Real.sqrt (y*(y+e)) ^ 2 = y*(y+e) := Real.sq_sqrt (by positivity)
  have h : 10*y/10 = y := by ring
  have hsq : (s * √(y*(y+e)))^2 = y*(y+e) := by rw [mul_pow, hs, hrs, one_mul]
  refine ⟨(mem_hyperbola_zero_iff _ _).2 ?_, ?_⟩
  · simpa [hyperbolaArc, h] using hsq
  · change 0 ≤ 10*y/10 ∧ 10*y/10 ≤ 1 ∧ _ ≤ (10*y/10)*(10*y/10+e)
    rw [h]
    exact ⟨hy, hy', hsq.le⟩

private theorem add_length_eq_length_union {S T : Set Plane} (hT : MeasurableSet T)
    (h : μH[1] (S ∩ T) = 0) : μH[1] S + μH[1] T = μH[1] (S ∪ T) := by
  simpa [h] using (measure_union_add_inter (μ := μH[1]) S hT).symm

private theorem arc_chord_measure (e s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    edist (hyperbolaArc e s a) (hyperbolaArc e s b) ≤ μH[1] (hyperbolaArc e s '' Icc a b) := by
  exact edist_le_length_of_isPreconnected _ (isPreconnected_Icc.image _
    (continuous_hyperbolaArc e s).continuousOn)
    (mem_image_of_mem _ (left_mem_Icc.mpr hab)) (mem_image_of_mem _ (right_mem_Icc.mpr hab))

private theorem two_chords_le_arc (e s : ℝ) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    edist (hyperbolaArc e s 0) (hyperbolaArc e s b) +
        edist (hyperbolaArc e s b) (hyperbolaArc e s 1) ≤
      μH[1] (hyperbolaArc e s '' Icc 0 1) := by
  have hm : MeasurableSet (hyperbolaArc e s '' Icc b 1) :=
    (isCompact_Icc.image (continuous_hyperbolaArc e s)).isClosed.measurableSet
  have hint : (hyperbolaArc e s '' Icc 0 b) ∩ (hyperbolaArc e s '' Icc b 1) ⊆
      {hyperbolaArc e s b} := by
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
    have huv : u = v := by
      have := congrArg (fun p : Plane => p 1) hEq
      simp only [hyperbolaArc, pt_y] at this
      linarith
    have hUb : u = b := le_antisymm hu.2 (huv ▸ hv.1)
    rw [hUb]
    exact mem_singleton _
  have hz : μH[1] ((hyperbolaArc e s '' Icc 0 b) ∩ (hyperbolaArc e s '' Icc b 1)) = 0 := by
    have h := measure_mono (μ := μH[1]) hint
    let := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ) < 1)
    exact le_antisymm (h.trans_eq (measure_singleton _)) bot_le
  calc
    _ ≤ μH[1] (hyperbolaArc e s '' Icc 0 b) + μH[1] (hyperbolaArc e s '' Icc b 1) :=
      add_le_add (arc_chord_measure e s hb.1) (arc_chord_measure e s hb.2)
    _ = μH[1] ((hyperbolaArc e s '' Icc 0 b) ∪ (hyperbolaArc e s '' Icc b 1)) :=
      add_length_eq_length_union hm hz
    _ ≤ _ := measure_mono (union_subset (image_mono (Icc_subset_Icc_right hb.2))
      (image_mono (Icc_subset_Icc_left hb.1)))

private theorem arc_chord_distance_lower {e s : ℝ} (he : 0 ≤ e)
    (he' : e ≤ 1/100) (hs : s^2 = 1) :
    hyperbolaChord e + e/150 ≤
      dist (hyperbolaArc e s 0) (hyperbolaArc e s (e/3)) +
      dist (hyperbolaArc e s (e/3)) (hyperbolaArc e s 1) := by
  let D := hyperbolaChord e
  let F := Real.sqrt (1+e)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hF2 : F^2 = 1+e := Real.sq_sqrt (by linarith)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D^2 = 101+e := Real.sq_sqrt (by linarith)
  have hDlo : 251/25 ≤ D := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 251/25) hD0, hD2]
    linarith
  have hFlo : F ≤ 101/100 := by
    rw [← sq_le_sq₀ hF0 (by norm_num : (0:ℝ) ≤ 101/100), hF2]
    linarith
  have hroot : √((e/3)*(e/3+e)) = 2*e/3 := by
    apply Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity) |>.2
    ring
  have harc0 : hyperbolaArc e s 0 = pt 0 0 := by simp [hyperbolaArc]
  have harcB : hyperbolaArc e s (e/3) = pt (s*(2*e/3)) (10*e/3) := by
    unfold hyperbolaArc
    rw [hroot]
    congr 1
    ring
  have harc1 : hyperbolaArc e s 1 = pt (s*F) 10 := by simp [hyperbolaArc, F]
  rw [harc0, harcB, harc1]
  have hOB : e * (1019/100) / 3 ≤ dist (pt 0 0) (pt (s*(2*e/3)) (10*e/3)) := by
    rw [← sq_le_sq₀ (by positivity : 0 ≤ e * (1019/100) / 3) dist_nonneg, dist_sq_coords]
    simp only [pt_x, pt_y, zero_sub, neg_sq, mul_pow, hs, one_mul]
    nlinarith only [sq_nonneg e]
  have hNC : ‖pt (s*F) 10‖ = D := by
    apply (sq_eq_sq₀ (norm_nonneg _) hD0).mp
    rw [norm_sq_pt, mul_pow, hs, one_mul, hD2, hF2]
    ring
  have hp := real_inner_le_norm (pt (s*F) 10)
    (pt (s*F) 10 - pt (s*(2*e/3)) (10*e/3))
  rw [hNC, ← dist_eq_norm, dist_comm] at hp
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, pt_x, pt_y, RCLike.inner_apply,
    RCLike.conj_to_real] at hp
  have hp' : D^2 - (2*F+100)*e/3 ≤ D * dist (pt (s*(2*e/3)) (10*e/3)) (pt (s*F) 10) := by
    calc
      _ = s*F*(s*F-s*(2*e/3)) + 10*(10-10*e/3) := by
        linear_combination -(F^2 - 2*e*F/3) * hs + hD2 - hF2
      _ ≤ _ := by convert hp using 1; ring
  have hmult : 2*F+100 ≤ (1017/100)*D := by linarith only [hFlo, hDlo]
  have htimes := mul_le_mul_of_nonneg_right hmult he
  have hBC : D - (1017/100)*e/3 ≤ dist (pt (s*(2*e/3)) (10*e/3)) (pt (s*F) 10) := by
    apply le_of_mul_le_mul_left ?_ (by linarith only [hDlo] : 0 < D)
    nlinarith only [hp', htimes]
  linarith only [hOB, hBC]

theorem hyperbolaArc_length_lower {e s : ℝ} (he : 0 ≤ e)
    (he' : e ≤ 1/100) (hs : s^2 = 1) :
    ENNReal.ofReal (hyperbolaChord e + e/150) ≤
      μH[1] (hyperbolaArc e s '' Icc 0 1) := by
  refine le_trans ?_ (two_chords_le_arc e s (b := e/3) ⟨by positivity, by linarith⟩)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (arc_chord_distance_lower he he' hs)

theorem hyperbola_length_lower {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/100) :
    ENNReal.ofReal (2 * (hyperbolaChord e + e/150)) ≤
      μH[1] (zeroSet (hyperbolaPolynomial e) ∩ hyperbolicCap e) := by
  let S := hyperbolaArc e 1 '' Icc 0 1
  let T := hyperbolaArc e (-1) '' Icc 0 1
  have hm : MeasurableSet T :=
    (isCompact_Icc.image (continuous_hyperbolaArc e (-1))).isClosed.measurableSet
  have hint : S ∩ T ⊆ {pt 0 0} := by
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, hev⟩⟩
    have huv : v = u := by
      have := congrArg (fun p : Plane => p 1) hev
      simp only [hyperbolaArc, pt_y] at this
      linarith
    subst v
    have hzero := congrArg (fun p : Plane => p 0) hev
    simp only [hyperbolaArc, pt_x, one_mul, neg_mul] at hzero
    have hs : √(u*(u+e)) = 0 := by linarith
    have hu0 : 0 ≤ u := hu.1
    have hs' := Real.sq_sqrt (show 0 ≤ u*(u+e) by positivity)
    have : u = 0 := by
      rw [hs] at hs'
      nlinarith only [hs', mul_nonneg hu0 he, hu0, sq_nonneg u]
    subst u
    simp [hyperbolaArc]
  have hz : μH[1] (S ∩ T) = 0 := by
    have h := measure_mono (μ := μH[1]) hint
    let := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ) < 1)
    exact le_antisymm (h.trans_eq (measure_singleton _)) bot_le
  have hnonneg : 0 ≤ hyperbolaChord e + e/150 := by
    exact add_nonneg (Real.sqrt_nonneg _) (by positivity)
  rw [two_mul, ENNReal.ofReal_add hnonneg hnonneg]
  calc
    _ ≤ μH[1] S + μH[1] T := add_le_add
      (hyperbolaArc_length_lower he he' (by norm_num)) (hyperbolaArc_length_lower he he' (by norm_num))
    _ = μH[1] (S ∪ T) := add_length_eq_length_union hm hz
    _ ≤ _ := measure_mono (union_subset (hyperbolaArc_subset he (by norm_num))
      (hyperbolaArc_subset he (by norm_num)))

end Mo152102

open MeasureTheory Set
open scoped ENNReal Interval

namespace Mo152102

open OMA.S_mo_152102

/-- Integrated speed bounds the Hausdorff length of the image of a smooth path. -/
theorem length_image_Icc_le_integral_speed
    {f v : ℝ → Plane} (hf : ∀ t, HasDerivAt f (v t) t)
    (hv : Continuous v) {a b : ℝ} :
    μH[1] (f '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖v t‖) := by
  classical
  let g : ℝ → ℝ := fun t => ∫ u in a..t, ‖v u‖
  have hdiff {s t : ℝ} (hst : s ≤ t) : dist (f s) (f t) ≤ g t - g s := by
    rw [dist_comm, dist_eq_norm]
    rw [show g t - g s = ∫ u in s..t, ‖v u‖ from
      intervalIntegral.integral_interval_sub_left
        (hv.norm.intervalIntegrable _ _) (hv.norm.intervalIntegrable _ _)]
    rw [← intervalIntegral.integral_deriv_eq_sub' f (funext fun u => (hf u).deriv)
      (fun u _ => (hf u).differentiableAt) hv.continuousOn]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  have hdist (s t : ℝ) : dist (f s) (f t) ≤ dist (g s) (g t) := by
    rcases le_total s t with h | h
    · rw [dist_comm (g s), Real.dist_eq]
      exact (hdiff h).trans (le_abs_self _)
    · rw [dist_comm (f s), Real.dist_eq]
      exact (hdiff h).trans (le_abs_self _)
  let k : ℝ → Plane := fun x => if h : x ∈ range g then f (Classical.choose h) else 0
  have hk (t : ℝ) : k (g t) = f t := by
    have ht : g t ∈ range g := mem_range_self t
    simp only [k, dif_pos ht]
    apply dist_eq_zero.mp
    exact le_antisymm (by simpa [Classical.choose_spec ht] using hdist (Classical.choose ht) t)
      dist_nonneg
  have hl : LipschitzOnWith 1 k (g '' Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
    simpa only [hk, NNReal.coe_one, one_mul] using hdist s t
  have hsubset : g '' Icc a b ⊆ Icc 0 (g b) := by
    rintro _ ⟨t, ht, rfl⟩
    have ha0 : g a = 0 := intervalIntegral.integral_same
    constructor
    · linarith only [ha0, hdiff ht.1, dist_nonneg (x := f a) (y := f t)]
    · linarith only [hdiff ht.2, dist_nonneg (x := f t) (y := f b)]
  have himage := hl.hausdorffMeasure_image_le (d := 1) (by norm_num)
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, image_image, hk] at himage
  refine himage.trans ((measure_mono hsubset).trans_eq ?_)
  rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal

/-- The missing ellipse estimate suffices for a counterexample of exact degree two. -/
theorem counterexample_of_ellipse_bound {e : ℝ} (he : 0 < e) (he' : e ≤ 1/100)
    (hbound : ∀ E : Set Plane, IsEllipse E → E ⊆ hyperbolicCap e →
      μH[1] E ≤ ENNReal.ofReal (2*(hyperbolaChord e + e/950) + e/100)) :
    ¬ (type_of% @OMA.S_mo_152102.main) := by
  intro hmain
  have hbody := hyperbolicCap_isConvexBody he.le (by linarith)
  have hupper := hmain (hyperbolicCap e) hbody 2 (by decide)
    (hyperbolaPolynomial e) (hyperbolaPolynomial_degree e)
  norm_num at hupper
  rw [mul_comm (2 : ℝ≥0∞), ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hupper
  have hp : longestInscribedEllipsePerimeter (hyperbolicCap e) ≤
      ENNReal.ofReal (2*(hyperbolaChord e + e/950) + e/100) := by
    unfold longestInscribedEllipsePerimeter
    exact iSup_le fun E => iSup_le fun hE => iSup_le fun hsub => hbound E hE hsub
  have hlt : ENNReal.ofReal (2*(hyperbolaChord e + e/950) + e/100) <
      ENNReal.ofReal (2*(hyperbolaChord e + e/150)) := by
    have hnonneg : 0 ≤ hyperbolaChord e := Real.sqrt_nonneg _
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  exact (not_lt_of_ge ((hyperbola_length_lower he.le he').trans hupper)) (hp.trans_lt hlt)

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real

noncomputable def unitCirclePath (t : ℝ) : Plane := pt (Real.cos t) (Real.sin t)
noncomputable def unitCircleVelocity (t : ℝ) : Plane := pt (-Real.sin t) (Real.cos t)

theorem unitCirclePath_sphere (t : ℝ) : unitCirclePath t ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
    unitCirclePath, norm_sq_pt]
  nlinarith only [Real.sin_sq_add_cos_sq t]

theorem unitCirclePath_image : unitCirclePath '' Icc 0 (2*π) = Metric.sphere 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    exact unitCirclePath_sphere _
  · intro u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) u
    rw [hu, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have h0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
      constructor <;> nlinarith only [hsq, sq_nonneg (u 1)]
    let t := Real.arccos (u 0)
    have ht := Real.arccos_nonneg (u 0)
    have ht' := Real.arccos_le_pi (u 0)
    have htcos : Real.cos t = u 0 := Real.cos_arccos h0.1 h0.2
    have htsin : Real.sin t = |u 1| := by
      change Real.sin (Real.arccos (u 0)) = _
      rw [Real.sin_arccos, show 1-(u 0)^2 = (u 1)^2 by linarith only [hsq], Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ u 1
    · refine ⟨t, ⟨ht, by linarith only [ht', Real.pi_pos]⟩, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · exact htcos
      · exact htsin.trans (abs_of_nonneg hy)
    · refine ⟨2*π-t, ⟨by linarith only [ht', Real.pi_pos], by linarith only [ht]⟩, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · change Real.cos (2*π-t) = _
        exact (Real.cos_two_pi_sub t).trans htcos
      · change Real.sin (2*π-t) = _
        calc
          _ = -Real.sin t := Real.sin_two_pi_sub t
          _ = u 1 := by rw [htsin, abs_of_neg (lt_of_not_ge hy), neg_neg]

theorem unitCirclePath_hasDerivAt (t : ℝ) :
    HasDerivAt unitCirclePath (unitCircleVelocity t) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun u : ℝ => (![Real.cos u, Real.sin u] : Fin 2 → ℝ))
      (![-Real.sin t, Real.cos t] : Fin 2 → ℝ) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem continuous_unitCircleVelocity : Continuous unitCircleVelocity :=
  continuous_pt.comp (Real.continuous_sin.neg.prodMk Real.continuous_cos)

theorem ellipse_hausdorff_length_le_speed (A : Plane ≃L[ℝ] Plane) (c : Plane) :
    μH[1] ((fun p => A p + c) '' Metric.sphere 0 1) ≤
      ENNReal.ofReal (∫ t in (0:ℝ)..(2*π), ‖A (unitCircleVelocity t)‖) := by
  rw [← unitCirclePath_image, image_image]
  exact length_image_Icc_le_integral_speed
    (fun t => ((A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (unitCirclePath_hasDerivAt t))).add_const c)
    (A.continuous.comp continuous_unitCircleVelocity)

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real

private theorem norm_weighted_pair_le {u v : Plane} {s t D k : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D)
    (huv : ‖u+v‖ ≤ 2*D-k) :
    ‖s • u + t • v‖ ≤ D*(s+t)-k*min s t := by
  let m := min s t
  have hm : 0 ≤ m := le_min hs ht
  have hms : m ≤ s := min_le_left _ _
  have hmt : m ≤ t := min_le_right _ _
  have heq : s • u + t • v = (s-m) • u + (t-m) • v + m • (u+v) := by module
  rw [heq]
  calc
    _ ≤ (‖(s-m) • u‖ + ‖(t-m) • v‖) + ‖m • (u+v)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = (s-m)*‖u‖+(t-m)*‖v‖+m*‖u+v‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, abs_of_nonneg (sub_nonneg.mpr hms),
        abs_of_nonneg (sub_nonneg.mpr hmt)]
    _ ≤ (s-m)*D+(t-m)*D+m*(2*D-k) := by gcongr
    _ = _ := by ring

private theorem triangle_deficit_ordered {a b c : Plane} {x y z D k : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxyz : x+y+z = 0)
    (ha : ‖a-c‖ ≤ D) (hb : ‖b-c‖ ≤ D) (hc : ‖(a-c)+(b-c)‖ ≤ 2*D-k) :
    ‖x • a + y • b + z • c‖ ≤ D/2*(|x|+|y|+|z|)-k*min (min |x| |y|) |z| := by
  have hz : z ≤ 0 := by linarith
  have heq : x • a + y • b + z • c = x • (a-c) + y • (b-c) := by
    rw [show z = -(x+y) by linarith]
    module
  rw [heq, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz,
    min_eq_left (show min x y ≤ -z from (min_le_left x y).trans (by linarith))]
  exact (norm_weighted_pair_le hx hy ha hb hc).trans_eq (by rw [show z = -(x+y) by linarith]; ring)

/-- Three zero-sum barycentric coefficients yield a deficit proportional to the
smallest absolute coefficient. The shape assumption bounds both edges and edge sums. -/
theorem triangle_barycentric_deficit (V : Fin 3 → Plane) (q : Fin 3 → ℝ) {D k : ℝ}
    (hq : q 0+q 1+q 2 = 0) (hD : ∀ i j, ‖V i-V j‖ ≤ D)
    (hk : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      ‖(V i-V l)+(V j-V l)‖ ≤ 2*D-k) :
    ‖q 0 • V 0 + q 1 • V 1 + q 2 • V 2‖ ≤
      D/2*(|q 0|+|q 1|+|q 2|)-k*min (min |q 0| |q 1|) |q 2| := by
  suffices hpos : ∀ r : Fin 3 → ℝ, r 0+r 1+r 2 = 0 →
      ((0 ≤ r 0 ∧ 0 ≤ r 1) ∨ (0 ≤ r 1 ∧ 0 ≤ r 2) ∨ (0 ≤ r 2 ∧ 0 ≤ r 0)) →
      ‖r 0 • V 0 + r 1 • V 1 + r 2 • V 2‖ ≤
        D/2*(|r 0|+|r 1|+|r 2|)-k*min (min |r 0| |r 1|) |r 2| by
    by_cases h : (0 ≤ q 0 ∧ 0 ≤ q 1) ∨ (0 ≤ q 1 ∧ 0 ≤ q 2) ∨ (0 ≤ q 2 ∧ 0 ≤ q 0)
    · exact hpos q hq h
    · have hn := hpos (fun i => -q i) (by linarith) (by push Not at h; grind)
      have heq : (-q 0) • V 0 + (-q 1) • V 1 + (-q 2) • V 2 =
          -(q 0 • V 0 + q 1 • V 1 + q 2 • V 2) := by module
      simpa only [heq, norm_neg, abs_neg] using hn
  intro r hr hp
  rcases hp with ⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hz, hx⟩
  · exact triangle_deficit_ordered hx hy hr (hD 0 2) (hD 1 2) (hk 0 1 2 (by decide) (by decide) (by decide))
  · have hi := triangle_deficit_ordered hy hz (show r 1+r 2+r 0 = 0 by linarith)
      (hD 1 0) (hD 2 0) (hk 1 2 0 (by decide) (by decide) (by decide))
    simpa only [add_assoc, add_left_comm, add_comm, min_assoc, min_left_comm, min_comm] using hi
  · have hi := triangle_deficit_ordered hz hx (show r 2+r 0+r 1 = 0 by linarith)
      (hD 2 1) (hD 0 1) (hk 2 0 1 (by decide) (by decide) (by decide))
    simpa only [add_assoc, add_left_comm, add_comm, min_assoc, min_left_comm, min_comm] using hi

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real RealInnerProductSpace

theorem integral_abs_sin_full : (∫ t in (0:ℝ)..(2*π), |Real.sin t|) = 4 := by
  have hf : Continuous fun t => |Real.sin t| := Real.continuous_sin.abs
  have hper : Function.Periodic (fun t => |Real.sin t|) π := by
    intro t
    simp [Real.sin_add_pi]
  have hhalf : (∫ t in (0:ℝ)..π, |Real.sin t|) = 2 := by
    calc
      _ = ∫ t in (0:ℝ)..π, Real.sin t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le Real.pi_pos.le] at ht
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)
      _ = _ := by rw [integral_sin]; norm_num
  rw [show 2*π = π+π by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π (π+π))]
  have h := hper.intervalIntegral_add_eq π 0
  rw [zero_add] at h
  rw [h, hhalf]
  norm_num

theorem integral_abs_circleInner (w : Plane) :
    (∫ t in (0:ℝ)..(2*π), abs (inner ℝ w (unitCircleVelocity t))) = 4 * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : Plane := (‖w‖⁻¹ : ℝ) • w
  have hnv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hw0.ne']
  have hv : v ∈ Metric.sphere 0 1 := by simpa [Metric.mem_sphere] using hnv
  rw [← unitCirclePath_image] at hv
  obtain ⟨φ, _, hφ⟩ := hv
  have heq : w = ‖w‖ • unitCirclePath φ := by
    rw [hφ]
    simp [v, smul_smul, mul_inv_cancel₀ hw0.ne']
  have hf (t : ℝ) : abs (inner ℝ w (unitCircleVelocity t)) = ‖w‖ * |Real.sin (φ - t)| := by
    conv_lhs => rw [heq]
    rw [real_inner_smul_left]
    simp only [PiLp.inner_apply, Fin.sum_univ_two,
      unitCirclePath, unitCircleVelocity, pt_x, pt_y, RCLike.inner_apply, RCLike.conj_to_real,
      abs_mul, abs_of_nonneg hw0.le, Real.sin_sub]
    congr 2
    ring
  simp_rw [hf, intervalIntegral.integral_const_mul]
  have hshift : (∫ t in (0:ℝ)..(2*π), |Real.sin (φ - t)|) = 4 := by
    have hflip (t : ℝ) : |Real.sin (φ-t)| = |Real.sin (t-φ)| := by
      rw [show φ-t = -(t-φ) by ring, Real.sin_neg, abs_neg]
    simp_rw [hflip]
    simp_rw [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_add_right (fun t => |Real.sin t|) (-φ)]
    have hper : Function.Periodic (fun t => |Real.sin t|) (2*π) := by
      intro t
      simp only [Real.sin_add_two_pi]
    rw [zero_add, add_comm (2*π), hper.intervalIntegral_add_eq (-φ) 0, zero_add, integral_abs_sin_full]
  rw [hshift, mul_comm]

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real RealInnerProductSpace

private def fourProjections (p q : ℝ) : Fin 4 → ℝ :=
  ![p, p+q, q, q-p]

private theorem fourProjections_small_unique {p q r : ℝ} (hr : 0 < r)
    (hn : r^2 ≤ p^2+q^2) {i j : Fin 4} (hi : |fourProjections p q i| < r/4)
    (hj : |fourProjections p q j| < r/4) : i = j := by
  by_contra hij
  have hpq : |p| ≤ r/2 ∧ |q| ≤ r/2 := by
    have hi' := abs_lt.mp hi
    have hj' := abs_lt.mp hj
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
    all_goals
      fin_cases i <;> fin_cases j
      all_goals first | exact (hij rfl).elim | (simp [fourProjections] at hi' hj'; linarith only [hi'.1,hi'.2,hj'.1,hj'.2,hr])
  have p2 := (sq_le_sq₀ (abs_nonneg p) (by positivity : 0 ≤ r/2)).2 hpq.1
  have q2 := (sq_le_sq₀ (abs_nonneg q) (by positivity : 0 ≤ r/2)).2 hpq.2
  simp only [sq_abs] at p2 q2
  nlinarith only [p2, q2, hn, sq_pos_of_pos hr]

private theorem some_large_projection {p q : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hn : ∀ i, r^2 ≤ (p i)^2+(q i)^2) :
    ∃ j, ∀ i, r/4 ≤ |fourProjections (p i) (q i) j| := by
  classical
  by_contra! h
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b hab
    exact fourProjections_small_unique hr (hn (f a)) (hf a) (by simpa only [hab] using hf b)
  have hc := Fintype.card_le_of_injective f hi
  norm_num at hc

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real RealInnerProductSpace

private noncomputable def quarterShifts : Fin 4 → ℝ := ![0, π/4, π/2, π-π/4]

private theorem circle_inner_complement_sq (w : Plane) (t : ℝ) :
    (inner ℝ w (unitCircleVelocity t))^2 +
      (-inner ℝ w (unitCirclePath t))^2 = ‖w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, unitCirclePath, unitCircleVelocity,
    pt_x, pt_y, RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
  linear_combination ((w 0)^2+(w 1)^2)*(Real.sin_sq_add_cos_sq t)

private theorem circle_shift_ratio (w : Plane) (t : ℝ) (j : Fin 4) :
    inner ℝ w (unitCircleVelocity (t+quarterShifts j)) =
      (![1, √2/2, 1, √2/2] : Fin 4 → ℝ) j *
      fourProjections (inner ℝ w (unitCircleVelocity t)) (-inner ℝ w (unitCirclePath t)) j := by
  have h (d : ℝ) : inner ℝ w (unitCircleVelocity (t+d)) =
      inner ℝ w (unitCircleVelocity t)*Real.cos d -
        inner ℝ w (unitCirclePath t)*Real.sin d := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, unitCirclePath, unitCircleVelocity,
      pt_x, pt_y, RCLike.inner_apply, RCLike.conj_to_real, Real.sin_add, Real.cos_add]
    ring
  rw [h]
  fin_cases j <;> simp [quarterShifts, fourProjections, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_sub, Real.sin_pi_sub] <;> ring

noncomputable def minCircleProjection (w : Fin 3 → Plane) (t : ℝ) : ℝ :=
  min (min (abs (inner ℝ (w 0) (unitCircleVelocity t)))
    (abs (inner ℝ (w 1) (unitCircleVelocity t))))
      (abs (inner ℝ (w 2) (unitCircleVelocity t)))

theorem integral_minCircleProjection_lower (w : Fin 3 → Plane) {r : ℝ}
    (hr : 0 < r) (hw : ∀ i, r ≤ ‖w i‖) :
    π*r/16 ≤ ∫ t in (0:ℝ)..(2*π), minCircleProjection w t := by
  let f := minCircleProjection w
  have hcont : Continuous f := by
    unfold f minCircleProjection
    have H (i : Fin 3) : Continuous (fun t => abs (inner ℝ (w i) (unitCircleVelocity t))) :=
      (continuous_const.inner continuous_unitCircleVelocity).abs
    exact ((H 0).min (H 1)).min (H 2)
  have hper : Function.Periodic f (2*π) := by
    intro t
    have h : unitCircleVelocity (t+2*π) = unitCircleVelocity t := by
      simp [unitCircleVelocity, Real.sin_add_two_pi, Real.cos_add_two_pi]
    simp only [f, minCircleProjection, h]
  have hnonneg (t : ℝ) : 0 ≤ f t := le_min (le_min (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have hpt (t : ℝ) : r/8 ≤ ∑ j : Fin 4, f (t+quarterShifts j) := by
    obtain ⟨j, hj⟩ := some_large_projection (p := fun i => inner ℝ (w i) (unitCircleVelocity t))
      (q := fun i => -inner ℝ (w i) (unitCirclePath t)) hr (fun i => by
        rw [circle_inner_complement_sq]; exact pow_le_pow_left₀ hr.le (hw i) 2)
    have hs : (1/2 : ℝ) ≤ (![1, √2/2, 1, √2/2] : Fin 4 → ℝ) j := by
      have : 1 ≤ √(2:ℝ) := by
        rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
        norm_num
      fin_cases j <;> norm_num <;> linarith
    have hh (i : Fin 3) : r/8 ≤ abs (inner ℝ (w i) (unitCircleVelocity (t+quarterShifts j))) := by
      have hs0 := (by norm_num : (0:ℝ) ≤ 1/2).trans hs
      rw [circle_shift_ratio, abs_mul, abs_of_nonneg hs0]
      exact (show r/8 = (1/2 : ℝ)*(r/4) by ring).le.trans
        (mul_le_mul hs (hj i) (by positivity) hs0)
    exact (le_min (le_min (hh 0) (hh 1)) (hh 2)).trans
      (Finset.single_le_sum (fun j _ => hnonneg (t+quarterShifts j)) (Finset.mem_univ j))
  have htrans (j : Fin 4) :
      (∫ t in (0:ℝ)..(2*π), f (t+quarterShifts j)) = ∫ t in (0:ℝ)..(2*π), f t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2*π),
      hper.intervalIntegral_add_eq (quarterShifts j) 0, zero_add]
  have hmon : (∫ t in (0:ℝ)..(2*π), r/8) ≤ (∫ t in (0:ℝ)..(2*π), ∑ j : Fin 4, f (t+quarterShifts j)) :=
    intervalIntegral.integral_mono_on (show 0 ≤ 2*π by positivity)
      (continuous_const.intervalIntegrable (μ := volume) 0 (2*π))
      ((continuous_finsetSum Finset.univ fun j _ =>
      hcont.comp (continuous_id.add_const (quarterShifts j))).intervalIntegrable (μ := volume) 0 (2*π))
      (fun t _ => hpt t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_finsetSum] at hmon
  · simp_rw [htrans, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmon
    linarith only [hmon]
  · exact fun j _ => (hcont.comp (continuous_id.add_const (quarterShifts j))).intervalIntegrable _ _

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real RealInnerProductSpace

noncomputable def enclosingTriangle (e : ℝ) : Set Plane :=
  {p | p 1 / 10 ≤ 1 ∧ |p 0| ≤ p 1 / 10 + e / 2}

noncomputable def triangleVertex (e : ℝ) : Fin 3 → Plane :=
  ![pt 0 (-5*e), pt (1+e/2) 10, pt (-(1+e/2)) 10]

noncomputable def triangleGradient (e : ℝ) : Fin 3 → Plane :=
  ![pt 0 (-1/(10*(1+e/2))), pt (1/(2*(1+e/2))) (1/(20*(1+e/2))),
    pt (-1/(2*(1+e/2))) (1/(20*(1+e/2)))]

noncomputable def triangleCoord (e : ℝ) (p : Plane) : Fin 3 → ℝ :=
  ![(1-p 1/10)/(1+e/2), (p 1/10+e/2+p 0)/(2*(1+e/2)),
    (p 1/10+e/2-p 0)/(2*(1+e/2))]

noncomputable def triangleLongestSide (e : ℝ) : ℝ := (1+e/2)*√101

theorem hyperbolicCap_subset_triangle {e : ℝ} (he : 0 ≤ e) :
    hyperbolicCap e ⊆ enclosingTriangle e := by
  intro p ⟨h0,h1,h2⟩
  refine ⟨h1, ?_⟩
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  nlinarith only [h2, sq_nonneg e]

theorem triangleCoord_nonneg {e : ℝ} (he : 0 ≤ e) {p : Plane} (hp : p ∈ enclosingTriangle e)
    (i : Fin 3) : 0 ≤ triangleCoord e p i := by
  have hL : 0 < 1+e/2 := by linarith
  obtain ⟨h1,h2⟩ := hp
  have hx := abs_le.mp h2
  fin_cases i
  · exact div_nonneg (by linarith) hL.le
  · exact div_nonneg (by linarith) (by positivity)
  · exact div_nonneg (by linarith) (by positivity)

theorem triangleCoord_sum {e : ℝ} (he : 0 ≤ e) (p : Plane) :
    triangleCoord e p 0 + triangleCoord e p 1 + triangleCoord e p 2 = 1 := by
  have hL : 1 + e/2 ≠ 0 := by linarith
  change (1-p 1/10)/(1+e/2) + (p 1/10+e/2+p 0)/(2*(1+e/2)) +
    (p 1/10+e/2-p 0)/(2*(1+e/2)) = 1
  field_simp
  ring

theorem triangleCoord_add {e : ℝ} (he : 0 ≤ e) (p q : Plane) (i : Fin 3) :
    triangleCoord e (p+q) i = triangleCoord e q i + inner ℝ (triangleGradient e i) p := by
  have hL : 1 + e/2 ≠ 0 := by linarith
  fin_cases i <;> simp [triangleCoord, triangleGradient, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, PiLp.add_apply] <;> field_simp <;> ring

theorem triangleGradient_expansion {e : ℝ} (he : 0 ≤ e) (p : Plane) :
    inner ℝ (triangleGradient e 0) p • triangleVertex e 0 +
      inner ℝ (triangleGradient e 1) p • triangleVertex e 1 +
      inner ℝ (triangleGradient e 2) p • triangleVertex e 2 = p := by
  have hL : 1 + e/2 ≠ 0 := by linarith
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [triangleGradient, triangleVertex, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

theorem triangleGradient_sum {e : ℝ} (he : 0 ≤ e) (p : Plane) :
    inner ℝ (triangleGradient e 0) p +
      inner ℝ (triangleGradient e 1) p +
      inner ℝ (triangleGradient e 2) p = 0 := by
  have h := triangleCoord_sum he p
  have h' := triangleCoord_sum he (0 : Plane)
  rw [show p = p + 0 by simp, triangleCoord_add he, triangleCoord_add he, triangleCoord_add he] at h
  linarith only [h,h']

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real RealInnerProductSpace

/-- Diagonalize the squared norm of the image of an affine ellipse's linear map. -/
theorem ellipse_principal_axes (A : Plane ≃L[ℝ] Plane) :
    ∃ (B : Plane ≃ₗᵢ[ℝ] Plane) (m b : ℝ), 0 < b ∧ b ≤ m ∧
      (∀ p : Plane, ‖A (B p)‖^2 = m^2*(p 0)^2 + b^2*(p 1)^2) ∧
      (∀ p : Plane, b * ‖p‖ ≤ ‖A p‖) := by
  let T : Plane →ₗ[ℝ] Plane := A.toLinearEquiv.toLinearMap
  let G := LinearMap.adjoint T ∘ₗ T
  let hG : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hrank : Module.finrank ℝ Plane = 2 := by simp
  let basis := hG.eigenvectorBasis hrank
  let B : Plane ≃ₗᵢ[ℝ] Plane := basis.repr.symm
  let m := ‖A (basis 0)‖
  let b := ‖A (basis 1)‖
  have heig (i : Fin 2) : ‖A (basis i)‖^2 = hG.eigenvalues hrank i := by
    have h := LinearMap.adjoint_inner_right T (basis i) (T (basis i))
    change inner ℝ (basis i) (G (basis i)) = inner ℝ (A (basis i)) (A (basis i)) at h
    rw [hG.apply_eigenvectorBasis hrank i, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one] at h
    simpa using h.symm
  have hb : 0 < b := by
    apply norm_pos_iff.mpr
    exact fun h => basis.orthonormal.ne_zero 1 (A.injective (by simpa using h))
  have hbm : b ≤ m := by
    rw [← sq_le_sq₀ hb.le (norm_nonneg _)]
    exact (heig 1).trans_le ((hG.eigenvalues_antitone hrank (show (0:Fin 2) ≤ 1 by decide)).trans_eq (heig 0).symm)
  have hn (p : Plane) : ‖A (B p)‖^2 = m^2*(p 0)^2 + b^2*(p 1)^2 := by
    have h := LinearMap.adjoint_inner_right T (B p) (T (B p))
    change inner ℝ (B p) (G (B p)) = inner ℝ (A (B p)) (A (B p)) at h
    rw [real_inner_self_eq_norm_sq] at h
    have hcoords (i : Fin 2) : basis.repr (G (B p)) i = hG.eigenvalues hrank i * p i := by
      exact (hG.eigenvectorBasis_apply_self_apply hrank (B p) i).trans (by
        change _ * basis.repr (basis.repr.symm p) i = _
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl)
    rw [← h, ← basis.repr.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [B, LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply,
      RCLike.conj_to_real]
    rw [hcoords 0, hcoords 1, ← heig 0, ← heig 1]
    change _ = m^2*(p 0)^2 + b^2*(p 1)^2
    ring
  refine ⟨B, m, b, hb, hbm, hn, ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := B.surjective p
  rw [B.norm_map, ← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hn]
  have hq : ‖q‖^2 = (q 0)^2+(q 1)^2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hb.le (hb.le.trans hbm)).2 hbm)) (sq_nonneg (q 0))]

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real RealInnerProductSpace

theorem triangle_edge_bounds {e : ℝ} (he : 0 ≤ e) :
    (∀ i j, ‖triangleVertex e i-triangleVertex e j‖ ≤ triangleLongestSide e) ∧
    (∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      ‖(triangleVertex e i-triangleVertex e l)+(triangleVertex e j-triangleVertex e l)‖ ≤
        2*triangleLongestSide e-1/20) := by
  have h101 : (√(101:ℝ))^2 = 101 := Real.sq_sqrt (by norm_num)
  have h101lo : (201/20:ℝ) - 1/1000 ≤ √(101:ℝ) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 201/20-1/1000) (Real.sqrt_nonneg _), h101]
    norm_num
  have hD0 : 0 ≤ triangleLongestSide e := by
    unfold triangleLongestSide
    positivity
  have hD2 : triangleLongestSide e ^ 2 = 101*(1+e/2)^2 := by
    unfold triangleLongestSide
    rw [mul_pow, h101]
    ring
  have hs : 20*(1+e/2) ≤ 2*triangleLongestSide e-1/20 := by
    unfold triangleLongestSide
    nlinarith only [he, h101lo, mul_nonneg he (sub_nonneg.mpr h101lo)]
  have hne : 0 ≤ 1+e/2 := by linarith
  constructor
  · intro i j
    rw [← sq_le_sq₀ (norm_nonneg _) hD0, ← dist_eq_norm, dist_sq_coords, hD2]
    fin_cases i <;> fin_cases j <;>
      simp [triangleVertex] <;> nlinarith only [he, sq_nonneg e]
  · intro i j l hij hil hjl
    have haux : 0 ≤ 20*(1+e/2) := by positivity
    refine le_trans ?_ hs
    rw [← sq_le_sq₀ (norm_nonneg _) haux, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals
      simp [triangleVertex, PiLp.sub_apply, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    all_goals
        nlinarith only [he, sq_nonneg e]

theorem triangle_gradient_lower {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (i : Fin 3) :
    (1/20:ℝ) ≤ ‖triangleGradient e i‖ := by
  have hL : 0 < 1+e/2 := by linarith
  have hf : (1/20:ℝ) ≤ 1/(10*(1+e/2)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hf' : (1/20:ℝ) ≤ 1/(2*(1+e/2)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/20) (norm_nonneg _)]
  have h0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hf 2
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hf' 2
  fin_cases i
  · change _ ≤ ‖pt 0 (-1/(10*(1+e/2)))‖^2
    rw [norm_sq_pt, zero_pow (by decide), zero_add, neg_div, neg_sq]
    exact h0
  · change _ ≤ ‖pt (1/(2*(1+e/2))) (1/(20*(1+e/2)))‖^2
    rw [norm_sq_pt]
    exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
  · change _ ≤ ‖pt (-1/(2*(1+e/2))) (1/(20*(1+e/2)))‖^2
    rw [norm_sq_pt, neg_div, neg_sq]
    exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem adjoint_lower_of_norm_lower {A : Plane ≃L[ℝ] Plane} {b : ℝ}
    (hA : ∀ p : Plane, b * ‖p‖ ≤ ‖A p‖) (g : Plane) :
    b * ‖g‖ ≤ ‖A.toContinuousLinearMap.adjoint g‖ := by
  by_cases hg : g = 0
  · simp [hg]
  let p := A.symm g
  have hp : A p = g := A.apply_symm_apply g
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr (by
    intro h
    exact hg (by rw [← hp, h, map_zero]))
  have hd := hA p
  rw [hp] at hd
  have hi := real_inner_le_norm (A.toContinuousLinearMap.adjoint g) p
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe, hp,
    real_inner_self_eq_norm_sq] at hi
  apply le_of_mul_le_mul_right ?_ hp0
  nlinarith only [hi, mul_le_mul_of_nonneg_right hd (norm_nonneg g)]

theorem ellipse_length_enclosingTriangle {e b : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hb : 0 < b) (A : Plane ≃L[ℝ] Plane) (c : Plane)
    (hA : ∀ p : Plane, b*‖p‖ ≤ ‖A p‖)
    (hinside : (fun p => A p+c) '' Metric.sphere 0 1 ⊆ enclosingTriangle e) :
    μH[1] ((fun p => A p+c) '' Metric.sphere 0 1) ≤
      ENNReal.ofReal (2*triangleLongestSide e - (π/6400)*b) := by
  let w : Fin 3 → Plane := fun i => A.toContinuousLinearMap.adjoint (triangleGradient e i)
  have hw (i : Fin 3) : b/20 ≤ ‖w i‖ := by
    exact (show b/20 = b*(1/20) by ring).le.trans
      ((mul_le_mul_of_nonneg_left (triangle_gradient_lower he he' i) hb.le).trans
        (adjoint_lower_of_norm_lower hA _))
  have hadj (i : Fin 3) (p : Plane) :
      inner ℝ (w i) p = inner ℝ (triangleGradient e i) (A p) :=
    ContinuousLinearMap.adjoint_inner_left A.toContinuousLinearMap _ _
  have hnorm (i : Fin 3) : ‖w i‖ ≤ triangleCoord e c i := by
    have hi : 0 < ‖w i‖ := (by positivity : 0 < b/20).trans_le (hw i)
    let p := (-(‖w i‖)⁻¹ : ℝ) • w i
    have hn : ‖p‖ = 1 := by simp [p, norm_smul, inv_mul_cancel₀ hi.ne']
    have hp : p ∈ Metric.sphere 0 1 := by simpa [Metric.mem_sphere] using hn
    have hc := triangleCoord_nonneg he (hinside (mem_image_of_mem _ hp)) i
    rw [triangleCoord_add he, ← hadj, real_inner_smul_right, real_inner_self_eq_norm_sq] at hc
    have hh : -(‖w i‖)⁻¹ * ‖w i‖^2 = -‖w i‖ := by field_simp
    change 0 ≤ triangleCoord e c i + (-(‖w i‖)⁻¹ * ‖w i‖^2) at hc
    rw [hh] at hc
    linarith
  have hsum : ‖w 0‖+‖w 1‖+‖w 2‖ ≤ 1 := by
    linarith only [hnorm 0, hnorm 1, hnorm 2, triangleCoord_sum he c]
  have hpoint (t : ℝ) : ‖A (unitCircleVelocity t)‖ ≤
      triangleLongestSide e/2 * (abs (inner ℝ (w 0) (unitCircleVelocity t)) +
        abs (inner ℝ (w 1) (unitCircleVelocity t)) +
        abs (inner ℝ (w 2) (unitCircleVelocity t))) - (1/20) * minCircleProjection w t := by
    have h := triangle_barycentric_deficit (triangleVertex e)
      (fun i => inner ℝ (w i) (unitCircleVelocity t))
      (by simp only [hadj]; exact triangleGradient_sum he _)
      (triangle_edge_bounds he).1 (triangle_edge_bounds he).2
    simpa only [minCircleProjection, hadj, triangleGradient_expansion he] using h
  have hinteg (i : Fin 3) : Continuous (fun t => abs (inner ℝ (w i) (unitCircleVelocity t))) :=
    (continuous_const.inner continuous_unitCircleVelocity).abs
  have hmin : Continuous (minCircleProjection w) := ((hinteg 0).min (hinteg 1)).min (hinteg 2)
  have hpoly := (((hinteg 0).add (hinteg 1)).add (hinteg 2)).const_mul (triangleLongestSide e/2)
  have hvel := (A.continuous.comp continuous_unitCircleVelocity).norm
  have h := intervalIntegral.integral_mono_on (μ := volume) (show 0 ≤ 2*π by positivity)
    (hvel.intervalIntegrable 0 (2*π))
    ((hpoly.sub (hmin.const_mul (1/20))).intervalIntegrable 0 (2*π)) (fun t _ => hpoint t)
  simp only [Pi.sub_apply, Function.comp_apply] at h
  rw [intervalIntegral.integral_sub (hpoly.intervalIntegrable _ _)
    ((hmin.const_mul _).intervalIntegrable _ _)] at h
  simp only [intervalIntegral.integral_const_mul, Pi.add_apply] at h
  have hsplit := intervalIntegral.integral_add
    (((hinteg 0).add (hinteg 1)).intervalIntegrable (μ := volume) 0 (2*π))
    ((hinteg 2).intervalIntegrable 0 (2*π))
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, intervalIntegral.integral_add
    ((hinteg 0).intervalIntegrable _ _) ((hinteg 1).intervalIntegrable _ _)] at h
  simp only [integral_abs_circleInner] at h
  have hmin' := integral_minCircleProjection_lower w (by positivity : 0 < b/20) hw
  have hD : 0 ≤ triangleLongestSide e := by unfold triangleLongestSide; positivity
  have hsum' : triangleLongestSide e * (‖w 0‖+‖w 1‖+‖w 2‖) ≤ triangleLongestSide e * 1 :=
    mul_le_mul_of_nonneg_left hsum hD
  exact (ellipse_hausdorff_length_le_speed A c).trans (ENNReal.ofReal_le_ofReal (by
    nlinarith only [h, hmin', hsum']))

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set Filter
open scoped ENNReal Interval Real Topology

noncomputable def principalSpeed (m b t : ℝ) : ℝ :=
  √(m^2 * Real.sin t ^ 2 + b^2 * Real.cos t ^ 2)

private noncomputable def thinError (b t : ℝ) : ℝ :=
  b * Real.cos t ^ 2 / (principalSpeed 1 b t + |Real.sin t|)

theorem continuous_principalSpeed (m b : ℝ) : Continuous (principalSpeed m b) := by
  unfold principalSpeed
  fun_prop

theorem principalSpeed_le_major {m b : ℝ} (hb : 0 ≤ b) (hbm : b ≤ m) (t : ℝ) :
    principalSpeed m b t ≤ m := by
  have hm := hb.trans hbm
  have hbs := (sq_le_sq₀ hb hm).2 hbm
  unfold principalSpeed
  rw [Real.sqrt_le_left hm]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbs) (sq_nonneg (Real.cos t)),
    congrArg (· * m^2) (Real.sin_sq_add_cos_sq t)]

private theorem principalSpeed_eq_sub (m b t : ℝ) :
    (principalSpeed m b t - m*|Real.sin t|) *
      (principalSpeed m b t + m*|Real.sin t|) = b^2 * Real.cos t^2 := by
  have hsq : principalSpeed m b t ^ 2 = m^2 * Real.sin t^2 + b^2 * Real.cos t^2 :=
    Real.sq_sqrt (by positivity)
  nlinarith only [hsq, congrArg (· * m^2) (sq_abs (Real.sin t))]

private theorem denom_pos {b t : ℝ} (hb : b ≠ 0) : 0 < principalSpeed 1 b t + |Real.sin t| := by
  by_cases hs : Real.sin t = 0
  · have hc : 0 < Real.cos t ^ 2 := by have h := Real.sin_sq_add_cos_sq t; rw [hs] at h; linarith
    unfold principalSpeed
    positivity
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hs)

private theorem abs_thinError_le_one (b t : ℝ) : |thinError b t| ≤ 1 := by
  by_cases hb : b = 0
  · simp [thinError, hb]
  rw [thinError, abs_div, abs_of_pos (denom_pos hb), div_le_iff₀ (denom_pos hb),
    one_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos t))]
  have hc : |Real.cos t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have h₁ : |b| * |Real.cos t| ≤ principalSpeed 1 b t := by
    unfold principalSpeed
    rw [← sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      mul_pow, sq_abs, sq_abs]
    nlinarith only [sq_nonneg (Real.sin t)]
  have h₂ : |b| * Real.cos t ^ 2 ≤ |b| * |Real.cos t| := by
    have hsq := sq_abs (Real.cos t)
    have h := mul_nonneg (abs_nonneg (Real.cos t)) (sub_nonneg.mpr hc)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h, hsq]) (abs_nonneg _)
  exact h₂.trans (h₁.trans (le_add_of_nonneg_right (abs_nonneg _)))

private theorem sin_ne_zero_ae : ∀ᵐ t : ℝ ∂volume, Real.sin t ≠ 0 := by
  have h : {t : ℝ | Real.sin t = 0} = range (fun k : ℤ => (k:ℝ)*π) := by
    ext t
    exact Real.sin_eq_zero_iff
  rw [ae_iff]
  push Not
  exact h ▸ (countable_range _).measure_zero volume

private theorem tendsto_thinError_integral :
    Tendsto (fun b : ℝ => ∫ t in (0:ℝ)..(2*π), thinError b t) (𝓝 0) (𝓝 0) := by
  let μ := volume.restrict (Ioc (0:ℝ) (2*π))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0:ℝ))
    (F := thinError) (f := fun _ => (0:ℝ)) (fun _ => 1)
    (Eventually.of_forall fun b => ((measurable_const.mul (Real.continuous_cos.pow 2).measurable).div
      ((continuous_principalSpeed 1 b).add Real.continuous_sin.abs).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using abs_thinError_le_one b t)
    (integrable_const 1) ?_
  · simpa [intervalIntegral.integral_of_le (show 0 ≤ 2*π by positivity), μ] using h
  · filter_upwards [ae_restrict_of_ae sin_ne_zero_ae (s := Ioc (0:ℝ) (2*π))] with t ht
    have hg : ContinuousAt (fun b => principalSpeed 1 b t + |Real.sin t|) (0:ℝ) := by
      unfold principalSpeed
      fun_prop
    have hden : principalSpeed 1 0 t + |Real.sin t| ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr ht)).ne'
    have hf : ContinuousAt (fun b => thinError b t) (0:ℝ) :=
      (continuous_id.mul continuous_const).continuousAt.div hg hden
    simpa [thinError] using hf.tendsto

theorem principalSpeed_integral_le {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ m b : ℝ, 1 ≤ m → 0 < b → b < δ →
      (∫ t in (0:ℝ)..(2*π), principalSpeed m b t) ≤ 4*m+η*b := by
  have hev := tendsto_thinError_integral.eventually (eventually_lt_nhds hη)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ,hδ,?_⟩
  intro m b hm hb hbd
  have hsmall' := hsmall (y := b) (by simpa [Real.dist_eq, abs_of_pos hb] using hbd)
  have hp (t : ℝ) : principalSpeed m b t ≤ m*|Real.sin t| + b*thinError b t := by
    have hden := denom_pos (t := t) hb.ne'
    have hsm : principalSpeed 1 b t ≤ principalSpeed m b t := by
      unfold principalSpeed
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_nonneg (show 0 ≤ m^2-1 by nlinarith only [hm, sq_nonneg (m-1)])
        (sq_nonneg (Real.sin t))]
    have hdenle : principalSpeed 1 b t + |Real.sin t| ≤ principalSpeed m b t + m*|Real.sin t| :=
      add_le_add hsm (by nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (abs_nonneg (Real.sin t))])
    have hdiff : 0 ≤ principalSpeed m b t - m*|Real.sin t| := by
      apply sub_nonneg.mpr
      unfold principalSpeed
      rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        mul_pow, sq_abs]
      exact le_add_of_nonneg_right (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hdenle hdiff
    rw [principalSpeed_eq_sub] at hmul
    have hbnd : principalSpeed m b t - m*|Real.sin t| ≤ b*thinError b t := by
      rw [thinError, ← mul_div_assoc, le_div_iff₀ hden]
      nlinarith only [hmul]
    linarith only [hbnd]
  have hf : Continuous (fun t => thinError b t) := by
    apply Continuous.div ((continuous_const.mul (Real.continuous_cos.pow 2)))
      ((continuous_principalSpeed 1 b).add Real.continuous_sin.abs)
    intro t
    exact (denom_pos (t := t) hb.ne').ne'
  have hg := Real.continuous_sin.abs.const_mul m
  have hk := hf.const_mul b
  have hl := intervalIntegral.integral_mono_on (μ := volume) (show 0 ≤ 2*π by positivity)
    ((continuous_principalSpeed m b).intervalIntegrable 0 (2*π))
    ((hg.add hk).intervalIntegrable 0 (2*π)) (fun t _ => hp t)
  simp only [Pi.add_apply] at hl
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_abs_sin_full] at hl
  nlinarith only [hl, mul_le_mul_of_nonneg_left hsmall'.le hb.le]

end Mo152102

namespace Mo152102

open OMA.S_mo_152102 MeasureTheory Set
open scoped ENNReal Interval Real

theorem hyperbola_ellipse_bound :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧
      ∀ E : Set Plane, IsEllipse E → E ⊆ hyperbolicCap e →
        μH[1] E ≤ ENNReal.ofReal (2*(hyperbolaChord e + e/950) + e/100) := by
  let k : ℝ := π/6400
  let K : ℝ := √101/k
  have hk : 0 < k := by positivity
  have hK : 0 < K := by positivity
  let η : ℝ := 1/(100*K)
  have hη : 0 < η := by positivity
  obtain ⟨δ,hδ,hspeed⟩ := principalSpeed_integral_le hη
  let e := min (1/100 : ℝ) (δ/(2*K))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e ≤ 1/100 := min_le_left _ _
  have heδ : K*e < δ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/100 : ℝ) (δ/(2*K))) hK.le
    have hh : K*(δ/(2*K)) = δ/2 := by field_simp
    linarith only [h, hh, hδ]
  refine ⟨e,he,he',?_⟩
  intro E hE hsub
  by_contra! hcontra
  obtain ⟨A,c,rfl⟩ := hE
  obtain ⟨B,m,b,hb,hbm,haxes,hA⟩ := ellipse_principal_axes A
  let D := hyperbolaChord e
  have hD : √(101:ℝ) ≤ D := Real.sqrt_le_sqrt (by linarith only [he])
  have hDlo : 10 ≤ D := by
    change 10 ≤ √(101+e)
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 10) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    linarith only [he]
  have htri := ellipse_length_enclosingTriangle he.le (by linarith only [he']) hb A c hA
    (hsub.trans (hyperbolicCap_subset_triangle he.le))
  have hrealTri := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith only [hDlo, he])).mp
    (hcontra.trans_le htri)
  have hbK : b ≤ K*e := by
    apply le_of_mul_le_mul_left ?_ hk
    have hKee : k*(K*e) = √101*e := by
      unfold K
      field_simp
    rw [hKee]
    change _ < 2*((1+e/2)*√101)-k*b at hrealTri
    nlinarith only [hrealTri, hD, he]
  have hbδ := hbK.trans_lt heδ
  let A' : Plane ≃L[ℝ] Plane := B.toContinuousLinearEquiv.trans A
  have hcomp (p : Plane) : A' p = A (B p) := rfl
  have hset : (fun p => A' p+c) '' Metric.sphere 0 1 =
      (fun p => A p+c) '' Metric.sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨B p, ?_, ?_⟩
      · simpa [Metric.mem_sphere, dist_zero_right, B.norm_map] using hp
      · simp [hcomp]
    · rintro ⟨p,hp,rfl⟩
      refine ⟨B.symm p, ?_, ?_⟩
      · simpa [Metric.mem_sphere, dist_zero_right, B.symm.norm_map] using hp
      · simp [hcomp]
  have hnorm (t : ℝ) : ‖A' (unitCircleVelocity t)‖ = principalSpeed m b t := by
    unfold principalSpeed
    rw [hcomp, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), haxes,
      Real.sq_sqrt (by positivity)]
    simp [unitCircleVelocity]
  have hP := ellipse_hausdorff_length_le_speed A' c
  rw [hset] at hP
  simp_rw [hnorm] at hP
  have hm : 1 ≤ m := by
    have hC := intervalIntegral.integral_mono_on (show 0 ≤ 2*π by positivity)
      ((continuous_principalSpeed m b).intervalIntegrable (μ := volume) 0 (2*π))
      (continuous_const.intervalIntegrable (μ := volume) 0 (2*π))
      (fun t _ => principalSpeed_le_major hb.le hbm t)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hC
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith only [hDlo,he])).mp (hcontra.trans_le hP)
    by_contra! hm
    nlinarith only [h, hC, hDlo, he, mul_nonneg (sub_nonneg.mpr hm.le) Real.pi_pos.le, Real.pi_lt_four]
  let u := pt 1 0
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [u, norm_sq_pt]
  have hpair : dist (A' u+c) (A' (-u)+c) = 2*m := by
    have hmu : ‖A' u‖ = m := by
      rw [hcomp, ← sq_eq_sq₀ (norm_nonneg _) (hb.le.trans hbm), haxes]
      simp [u]
    rw [dist_add_right, dist_eq_norm, map_neg, sub_neg_eq_add, ← two_smul ℝ,
      norm_smul, hmu]
    norm_num
  have hu₁ : A' u+c ∈ hyperbolicCap e := by
    apply hsub
    rw [← hset]
    exact mem_image_of_mem _ (by simpa [Metric.mem_sphere])
  have hu₂ : A' (-u)+c ∈ hyperbolicCap e := by
    apply hsub
    rw [← hset]
    exact mem_image_of_mem _ (by simpa [Metric.mem_sphere])
  have hdiam := hyperbolicCap_dist_le he.le (by linarith only [he']) hu₁ hu₂
  rw [hpair] at hdiam
  have hsmall := hspeed m b hm hb hbδ
  have hηe : η*b ≤ e/100 := by
    have h := mul_le_mul_of_nonneg_left hbK hη.le
    have hh : η*(K*e) = e/100 := by
      unfold η
      field_simp
    exact h.trans_eq hh
  have hdone : (∫ t in (0:ℝ)..(2*π), principalSpeed m b t) ≤
      2*(hyperbolaChord e+e/950)+e/100 := by linarith only [hdiam,hsmall,hηe]
  exact (not_lt_of_ge (hP.trans (ENNReal.ofReal_le_ofReal hdone))) hcontra

end Mo152102

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152102.main) := by
  obtain ⟨e,he,he',hE⟩ := Mo152102.hyperbola_ellipse_bound
  exact Mo152102.counterexample_of_ellipse_bound he he' hE
