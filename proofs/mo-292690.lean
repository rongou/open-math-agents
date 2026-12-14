import OMAStatements.S_mo_292690

/- Crux: For every g : (Fin 2 → ℝ) → ℝ with ContDiff ℝ 2 g, if
there exists R : ℝ with 0 ≤ R such that for every x : Fin 2 → ℝ
with R < ‖x‖ the determinant of hessian g x is strictly positive,
and x ↦ (hessian g x).det is Lebesgue integrable on Fin 2 → ℝ,
then its Lebesgue integral is nonnegative. -/

open OMA.S_mo_292690 MeasureTheory Set Filter
open scoped Topology NNReal

private abbrev Plane := Fin 2 → ℝ

private noncomputable def gaussian (a : ℝ) (x : Plane) : ℝ :=
  Real.exp (-a * x 0 ^ 2) * Real.exp (-a * x 1 ^ 2)

private theorem gaussian_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (gaussian a) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ : Fin 2 → Type)
  have h : Integrable (fun z : ℝ × ℝ =>
      Real.exp (-a * z.1 ^ 2) * Real.exp (-a * z.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)
  exact (volume_preserving_piFinTwo (fun _ => ℝ)).integrable_comp_of_integrable h

private theorem gaussian_integral {a : ℝ} (ha : 0 < a) :
    ∫ x, gaussian a x = Real.pi / a := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ : Fin 2 → Type)
  calc
    ∫ x, gaussian a x =
        ∫ z : ℝ × ℝ, Real.exp (-a * z.1 ^ 2) * Real.exp (-a * z.2 ^ 2)
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      exact (volume_preserving_piFinTwo (fun _ => ℝ)).integral_comp
        e.measurableEmbedding (fun z : ℝ × ℝ =>
          Real.exp (-a * z.1 ^ 2) * Real.exp (-a * z.2 ^ 2))
    _ = Real.pi / a := by
      calc
        _ = (∫ x : ℝ, Real.exp (-a * x ^ 2)) *
            (∫ x : ℝ, Real.exp (-a * x ^ 2)) := integral_prod_mul _ _
        _ = _ := by rw [integral_gaussian, ← sq,
        Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]

private noncomputable def counterexample (x : Plane) : ℝ :=
  gaussian 1 x - 3 * gaussian 2 x

private theorem counterexample_continuous : Continuous counterexample := by
  unfold counterexample gaussian
  fun_prop

private theorem counterexample_integrable : Integrable counterexample := by
  exact (gaussian_integrable one_pos).sub ((gaussian_integrable (by norm_num : (0:ℝ) < 2)).const_mul 3)

private theorem counterexample_integral : (∫ x, counterexample x) < 0 := by
  unfold counterexample
  rw [integral_sub (gaussian_integrable one_pos)
      ((gaussian_integrable (by norm_num : (0:ℝ) < 2)).const_mul 3),
    integral_const_mul, gaussian_integral one_pos,
    gaussian_integral (by norm_num : (0:ℝ) < 2)]
  linarith [Real.pi_pos]

private theorem counterexample_positive {x : Plane} (hx : 2 < ‖x‖) :
    0 < counterexample x := by
  have hbig : 4 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra! h
    apply (not_le_of_gt hx)
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i
    · change -2 ≤ x 0 ∧ x 0 ≤ 2
      constructor
      · by_contra! h'
        nlinarith [sq_nonneg (x 1), mul_pos (show 0 < -2 - x 0 by linarith)
          (show 0 < 2 - x 0 by linarith)]
      · by_contra! h'
        nlinarith [sq_nonneg (x 1), mul_pos (show 0 < x 0 - 2 by linarith)
          (show 0 < x 0 + 2 by linarith)]
    · change -2 ≤ x 1 ∧ x 1 ≤ 2
      constructor
      · by_contra! h'
        nlinarith [sq_nonneg (x 0), mul_pos (show 0 < -2 - x 1 by linarith)
          (show 0 < 2 - x 1 by linarith)]
      · by_contra! h'
        nlinarith [sq_nonneg (x 0), mul_pos (show 0 < x 1 - 2 by linarith)
          (show 0 < x 1 + 2 by linarith)]
  let s := x 0 ^ 2 + x 1 ^ 2
  have he : 3 < Real.exp s := by
    have hh := Real.add_one_le_exp s
    change 4 < s at hbig
    linarith
  have hmul : 0 < Real.exp (-2 * s) * (Real.exp s - 3) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr he)
  have hg (a : ℝ) : gaussian a x = Real.exp (-a * s) := by
    unfold gaussian
    rw [← Real.exp_add]
    congr 1
    dsimp [s]
    ring
  rw [counterexample, hg, hg]
  rw [mul_sub, ← Real.exp_add] at hmul
  rw [show -2 * s + s = -1 * s by ring, mul_comm (Real.exp (-2 * s)) 3] at hmul
  exact hmul

private noncomputable def second (g : Plane → ℝ) (x : Plane) :=
  fderiv ℝ (fderiv ℝ g) x

private theorem first_contDiff {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fderiv ℝ g) :=
  hg.fderiv_right (by norm_num)

private theorem second_continuous {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (second g) := by
  have h : ContDiff ℝ 0 (second g) := (first_contDiff hg).fderiv_right (by norm_num)
  exact h.continuous

private theorem hessian_entry {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Plane) (i j : Fin 2) :
    hessian g x i j = second g x (Pi.single j 1) (Pi.single i 1) := by
  have h := ((first_contDiff hg).differentiable (by simp) x).hasFDerivAt
  have he := h.clm_apply (hasFDerivAt_const (Pi.single i 1 : Plane) x)
  simpa [hessian, second] using congrArg (fun D : Plane →L[ℝ] ℝ => D (Pi.single j 1))
    he.fderiv

private theorem hessian_symmetric {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Plane) :
    hessian g x 1 0 = hessian g x 0 1 := by
  rw [hessian_entry hg, hessian_entry hg]
  exact ((hg.contDiffAt : ContDiffAt ℝ 2 g x).isSymmSndFDerivAt
    (by simp [minSmoothness])) _ _

private theorem split_plane (v : Plane) :
    v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

private theorem second_quadratic {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (x v : Plane) :
    second g x v v =
      hessian g x 0 0 * (v 0)^2 + 2 * hessian g x 0 1 * (v 0) * (v 1) +
        hessian g x 1 1 * (v 1)^2 := by
  rw [hessian_entry hg, hessian_entry hg, hessian_entry hg]
  have hsym := hessian_symmetric hg x
  rw [hessian_entry hg, hessian_entry hg] at hsym
  conv_lhs => rw [split_plane v]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hsym]
  ring

private theorem quadratic_definite {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Plane) (ha : 0 < hessian g x 0 0) (hdet : 0 < (hessian g x).det)
    (v : Plane) (hv : v ≠ 0) : 0 < second g x v v := by
  rw [second_quadratic hg]
  rw [Matrix.det_fin_two, hessian_symmetric hg] at hdet
  by_cases hy : v 1 = 0
  · have hx : v 0 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i <;> assumption
    simp [hy, mul_pos ha (sq_pos_of_ne_zero hx)]
  · have hsum := add_pos_of_nonneg_of_pos
      (sq_nonneg (hessian g x 0 0 * v 0 + hessian g x 0 1 * v 1))
      (mul_pos hdet (sq_pos_of_ne_zero hy))
    apply pos_of_mul_pos_left _ ha.le
    convert hsum using 1 <;> ring

private theorem exterior_preconnected (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {x : Plane | R < ‖x‖} := by
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Plane)]
    simp [Plane]
  have hs := (isPathConnected_sphere hrank (0 : Plane) (r := 1) zero_le_one).isConnected
  have heq : {x : Plane | R < ‖x‖} =
      (fun z : ℝ × Plane => z.1 • z.2) '' (Ioi R ×ˢ Metric.sphere 0 1) := by
    ext x
    constructor
    · intro hx
      have hnx : 0 < ‖x‖ := hR.trans_lt hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      · dsimp
        rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have ht' : 0 < t := hR.trans_lt ht
      rw [Metric.mem_sphere, dist_zero_right] at hv
      change R < ‖t • v‖
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht', hv] using ht
  rw [heq]
  exact ((convex_Ioi R).isPreconnected.prod hs.isPreconnected).image _ (by fun_prop)

private theorem exterior_sign {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ x, R < ‖x‖ → 0 < (hessian g x).det) :
    (∀ x, R < ‖x‖ → 0 < hessian g x 0 0) ∨
      (∀ x, R < ‖x‖ → hessian g x 0 0 < 0) := by
  have hc : Continuous (fun x => hessian g x 0 0) := by
    simp_rw [hessian_entry hg]
    exact ((second_continuous hg).clm_apply continuous_const).clm_apply continuous_const
  have hn x (hx : R < ‖x‖) : hessian g x 0 0 ≠ 0 := by
    intro hz
    have hh := hp x hx
    rw [Matrix.det_fin_two, hessian_symmetric hg, hz] at hh
    nlinarith [sq_nonneg (hessian g x 0 1)]
  by_cases h : ∀ x, R < ‖x‖ → 0 < hessian g x 0 0
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨x, hx, hs⟩ := h
    intro y hy
    by_contra! ht
    have hz := (exterior_preconnected R hR).intermediate_value hx hy hc.continuousOn
      (show 0 ∈ Icc (hessian g x 0 0) (hessian g y 0 0) from ⟨hs, ht⟩)
    obtain ⟨z, hz, he⟩ := hz
    exact hn z hz he

private theorem line_derivative {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g (x + t • v) v) t := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpath)

private theorem line_second {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ g (x + s • v) v)
      (second g (x + t • v) v v) t := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  have h := (((first_contDiff hg).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpath)
  simpa [second] using h.clm_apply (hasDerivAt_const t v)

private theorem convex_where_second_nonneg {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    {S : Set Plane} (hS : Convex ℝ S) (hn : ∀ x ∈ S, ∀ v, 0 ≤ second g x v v) :
    ConvexOn ℝ S g := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S := by
    intro t ht
    have hs := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (show (1 - t) + t = 1 by ring)
    convert hs using 1
    module
  have hc : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => g (x + t • (y - x))) := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · exact fun t _ => (line_derivative hg x (y - x) t).differentiableAt.differentiableWithinAt
    · simp_rw [funext (fun t => (line_derivative hg x (y - x) t).deriv)]
      exact fun t _ => (line_second hg x (y - x) t).differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (deriv (fun s => g (x + s • (y - x)))) t
      rw [show deriv (fun s => g (x + s • (y - x))) =
        (fun t => fderiv ℝ g (x + t • (y - x)) (y - x)) from
        funext (fun t => (line_derivative hg x (y - x) t).deriv),
        (line_second hg x (y - x) t).deriv]
      exact hn _ (hline t ht) _
  have hh := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simp only [smul_zero, smul_one, zero_smul, one_smul, add_zero, add_sub_cancel] at hh
  convert hh using 2
  have h : a = 1 - b := by linarith
  rw [h]
  module

private theorem hessian_neg {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (x : Plane) :
    hessian (-g) x = -hessian g x := by
  ext i j
  change hessian (fun y => -g y) x i j = -hessian g x i j
  rw [hessian_entry hg.neg, hessian_entry hg]
  have hd : fderiv ℝ (fun y => -g y) = fun y => -(fderiv ℝ g y) := by
    funext y
    exact ((hg.differentiable (by simp) y).hasFDerivAt.neg).fderiv
  unfold second
  rw [hd]
  have hn := ((first_contDiff hg).differentiable (by simp) x).hasFDerivAt.neg.fderiv
  change fderiv ℝ (fun y => -fderiv ℝ g y) x = _ at hn
  rw [hn]
  simp

private theorem det_nonnegative_of_second {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Plane) (h : ∀ v, 0 ≤ second g x v v) :
    0 ≤ (hessian g x).det := by
  let a := hessian g x 0 0
  let b := hessian g x 0 1
  let c := hessian g x 1 1
  have hq (u v : ℝ) : 0 ≤ a*u^2+2*b*u*v+c*v^2 := by
    have hv := h (Pi.single (0 : Fin 2) u + Pi.single (1 : Fin 2) v)
    rw [second_quadratic hg] at hv
    simpa [a,b,c] using hv
  have ha : 0 ≤ a := by simpa using hq 1 0
  have hc : 0 ≤ c := by simpa using hq 0 1
  rw [Matrix.det_fin_two, hessian_symmetric hg]
  change 0 ≤ a*c-b*b
  by_cases ha' : a = 0
  · have hb := hq (-(c+1)/(2*b)) 1
    by_cases hb' : b = 0
    · simp [ha', hb']
    simp only [ha', zero_mul, zero_add, one_pow, mul_one] at hb
    field_simp at hb
    rcases lt_or_gt_of_ne hb' with hbn | hbp <;> nlinarith
  · have hb := hq (-b) a
    by_contra! hn
    have := mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm ha')) hn
    nlinarith

private noncomputable def grad (g : Plane → ℝ) (x : Plane) : Plane :=
  fun i => fderiv ℝ g x (Pi.single i 1)

private theorem grad_contDiff {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (grad g) := by
  apply contDiff_pi.mpr
  intro i
  exact (first_contDiff hg).clm_apply contDiff_const

private theorem jac_entry {F : Plane → Plane} (hf : Differentiable ℝ F) (x : Plane) (i j : Fin 2) :
    fderiv ℝ F x (Pi.single j 1) i =
      fderiv ℝ (fun x => F x i) x (Pi.single j 1) := by
  have h := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x (hf x).hasFDerivAt
  exact (congrArg (fun D : Plane →L[ℝ] ℝ => D (Pi.single j 1)) h.fderiv).symm

private theorem det_formula (D : Plane →L[ℝ] Plane) :
    D.det = D (Pi.single 0 1) 0 * D (Pi.single 1 1) 1 -
      D (Pi.single 1 1) 0 * D (Pi.single 0 1) 1 := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Pi.basisFun_apply]

private theorem grad_det {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (x : Plane) :
    (fderiv ℝ (grad g) x).det = (hessian g x).det := by
  rw [det_formula, Matrix.det_fin_two]
  simp only [jac_entry ((grad_contDiff hg).differentiable (by simp)), grad, hessian, Matrix.of_apply]

private theorem det_shift (D : Plane →L[ℝ] Plane) (t : ℝ) :
    ((ContinuousLinearMap.id ℝ Plane) + t • D).det =
      1 + t * (D (Pi.single 0 1) 0 + D (Pi.single 1 1) 1) + t^2 * D.det := by
  rw [det_formula, det_formula D]
  simp [Pi.single_apply]
  ring

private theorem derivative_zero_off {F : Plane → Plane} {R : ℝ}
    (hF : ∀ x, R < ‖x‖ → F x = 0) {x : Plane} (hx : R < ‖x‖) : fderiv ℝ F x = 0 := by
  have hN : ∀ᶠ y in 𝓝 x, R < ‖y‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have he : F =ᶠ[𝓝 x] (fun _ => (0 : Plane)) := hN.mono (fun y hy => hF y hy)
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const (0 : Plane) x).fderiv

private theorem perturbation_bijective {F : Plane → Plane} {K : ℝ≥0}
    (hF : LipschitzWith K F) (t : ℝ≥0) (ht : t * K < 1) :
    Function.Bijective (fun x => x + (t : ℝ) • F x) := by
  have hdist (x y : Plane) :
      ‖(t : ℝ) • (F x - F y)‖ ≤ (t * K : ℝ≥0) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul x y) t.coe_nonneg
  have hlt : (↑(t*K) : ℝ) < 1 := by exact_mod_cast ht
  constructor
  · intro x y h
    by_contra hxy
    have hsub : x - y = -((t : ℝ) • (F x - F y)) := by
      rw [smul_sub]
      linear_combination h
    have hne : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hb := hdist x y
    rw [← norm_neg, ← hsub] at hb
    nlinarith
  · intro p
    let T := fun x => p - (t : ℝ) • F x
    have hT : ContractingWith (t * K) T := by
      refine ⟨ht, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(p - (t : ℝ) • F x) - (p - (t : ℝ) • F y)‖ ≤ _
      rw [show (p - (t : ℝ) • F x) - (p - (t : ℝ) • F y) =
        -((t : ℝ) • (F x - F y)) by module, norm_neg]
      exact hdist x y
    let x := hT.fixedPoint T
    have hx : p - (t : ℝ) • F x = x := hT.fixedPoint_isFixedPt
    exact ⟨x, by linear_combination -hx⟩

private theorem compact_jacobian_zero (F : Plane → Plane) (hF : ContDiff ℝ 1 F)
    (R : ℝ) (hzero : ∀ x, R < ‖x‖ → F x = 0) :
    (∫ x, (fderiv ℝ F x).det) = 0 := by
  let B := Metric.closedBall (0 : Plane) R
  let D := fderiv ℝ F
  have hD : Continuous D := by
    exact (hF.fderiv_right (m := 0) (by norm_num)).continuous
  have hdif := hF.differentiable (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn hD.continuousOn
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hK x : ‖D x‖ ≤ (K : ℝ) := by
    by_cases hx : x ∈ B
    · exact (hM x hx).trans (le_max_left _ _)
    · have hh : R < ‖x‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
      change ‖fderiv ℝ F x‖ ≤ _
      rw [derivative_zero_off hzero hh, norm_zero]
      exact K.coe_nonneg
  have hLip : LipschitzWith K F := by
    rw [← lipschitzOnWith_univ]
    exact convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hdif x) (fun x _ => by exact_mod_cast hK x)
  let A := fun x => D x (Pi.single 0 1) 0 + D x (Pi.single 1 1) 1
  let J := fun x => (D x).det
  have hA : Continuous A := by
    dsimp [A]
    fun_prop
  have hJ : Continuous J := by
    simp only [J, det_formula]
    fun_prop
  have hIntA : IntegrableOn A B :=
    hA.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) R)
  have hIntJ : IntegrableOn J B :=
    hJ.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) R)
  have hIntOne : IntegrableOn (fun _ : Plane => (1 : ℝ)) B :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have harea (t : ℝ≥0) (ht : 0 < t) (hsmall : ((t * K : ℝ≥0) : ℝ) ≤ 1/4) :
      (↑t : ℝ) * (∫ x in B, A x) + (↑t : ℝ)^2 * (∫ x in B, J x) = 0 := by
    let P := fun x => x + (t : ℝ) • F x
    have hbij := perturbation_bijective hLip t (by exact_mod_cast (show ((t*K : ℝ≥0) : ℝ) < 1 by linarith))
    have hoff x (hx : x ∉ B) : P x = x := by
      have hh : R < ‖x‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
      simp [P, hzero x hh]
    have himage : P '' B = B := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_contra hn
        exact hn ((hbij.1 (hoff (P x) hn)).symm ▸ hx)
      · intro hy
        obtain ⟨x, rfl⟩ := hbij.2 y
        exact ⟨x, by by_contra hn; exact hn (hoff x hn ▸ hy), rfl⟩
    have hder (x : Plane) : HasFDerivAt P (ContinuousLinearMap.id ℝ Plane + (t : ℝ) • D x) x :=
      (hasFDerivAt_id x).add ((hdif x).hasFDerivAt.const_smul (t : ℝ))
    have hbnd (x : Plane) (i j : Fin 2) :
        |(t : ℝ) * D x (Pi.single j 1) i| ≤ 1/4 := by
      have hsingle : ‖(Pi.single j (1 : ℝ) : Plane)‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          by_cases hi : i = j
          · simp [hi]
          · simp [Pi.single_apply, Ne.symm hi]
        · simpa using norm_le_pi_norm (Pi.single j (1 : ℝ) : Plane) j
      have hnorm := (D x).le_opNorm (Pi.single j 1)
      rw [hsingle, mul_one] at hnorm
      have hi := norm_le_pi_norm (D x (Pi.single j 1)) i
      rw [Real.norm_eq_abs] at hi
      rw [abs_mul, abs_of_nonneg t.coe_nonneg]
      exact (mul_le_mul_of_nonneg_left (hi.trans (hnorm.trans (hK x))) t.coe_nonneg).trans hsmall
    have hsign x : 0 ≤ (ContinuousLinearMap.id ℝ Plane + (t : ℝ) • D x).det := by
      rw [det_formula]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add]
      have h0 := (abs_le.mp (hbnd x 0 0)).1
      have h1 := (abs_le.mp (hbnd x 1 1)).1
      have hd : (3/4 : ℝ) * (3/4) ≤
          (1 + (t : ℝ) * D x (Pi.single 0 1) 0) *
          (1 + (t : ℝ) * D x (Pi.single 1 1) 1) := by
        apply mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have ho : (t : ℝ) * D x (Pi.single 1 1) 0 *
          ((t : ℝ) * D x (Pi.single 0 1) 1) ≤ (1/4 : ℝ) * (1/4) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hbnd x 0 1) (hbnd x 1 0) (abs_nonneg _) (by norm_num)
      linarith
    have he := integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := B) measurableSet_closedBall (fun x _ => (hder x).hasFDerivWithinAt)
      hbij.1.injOn (fun _ : Plane => (1 : ℝ))
    rw [himage] at he
    simp only [smul_eq_mul, mul_one] at he
    simp_rw [fun x => abs_of_nonneg (hsign x), det_shift] at he
    change (∫ x in B, (1 : ℝ)) = (∫ x in B, (1 : ℝ) + ↑t * A x + (↑t : ℝ)^2 * J x) at he
    have hIntSum : IntegrableOn (fun x => (1 : ℝ) + (t : ℝ) * A x) B :=
      hIntOne.add (hIntA.const_mul _)
    rw [integral_add hIntSum (hIntJ.const_mul ((t : ℝ)^2)),
      integral_add hIntOne (hIntA.const_mul (t : ℝ)), integral_const_mul, integral_const_mul] at he
    linarith
  let t : ℝ≥0 := (8 * (K + 1))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₂ : 0 < 2 * t := by positivity
  have hsmall : ((2 * t * K : ℝ≥0) : ℝ) ≤ 1/4 := by
    push_cast
    dsimp [t]
    push_cast
    have hp : 0 < (8 : ℝ) * ((K : ℝ)+1) := by positivity
    rw [inv_eq_one_div]
    field_simp
    linarith [K.coe_nonneg]
  have hsmall' : ((t * K : ℝ≥0) : ℝ) ≤ 1/4 := by
    push_cast at hsmall ⊢
    have hp : 0 ≤ (t : ℝ) * K := by positivity
    linarith
  have h1 := harea t ht hsmall'
  have h2 := harea (2*t) ht₂ hsmall
  push_cast at h2
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hJzero : (∫ x in B, J x) = 0 := by
    have hp : (2 * (t : ℝ)^2) * (∫ x in B, J x) = 0 := by linear_combination h2 - 2*h1
    exact (mul_eq_zero.mp hp).resolve_left (by positivity)
  change (∫ x, J x) = 0
  rw [← hJzero]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hh : R < ‖x‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
  simp [J, D, derivative_zero_off hzero hh, det_formula]

private theorem det_continuous {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    Continuous (fun x => (fderiv ℝ F x).det) := by
  have hD := (hF.fderiv_right (m := 0) (by norm_num)).continuous
  simp only [det_formula]
  fun_prop

private theorem replacement_mass (F G : Plane → Plane) (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (R : ℝ) (hR : 0 ≤ R)
    (heq : ∀ x, R < ‖x‖ → F x = G x) (hpos : ∀ x, 0 ≤ (fderiv ℝ G x).det)
    (hFpos : ∀ x, R < ‖x‖ → 0 ≤ (fderiv ℝ F x).det)
    (hint : Integrable (fun x => (fderiv ℝ F x).det)) :
    0 ≤ ∫ x, (fderiv ℝ F x).det := by
  let B := Metric.ball (0 : Plane) (R+1)
  let b : ContDiffBump (0 : Plane) := ⟨R+1, R+2, by linarith, by linarith⟩
  let U := fun x => b x • F x
  let V := fun x => b x • G x
  have hU : ContDiff ℝ 1 U := b.contDiff.smul hF
  have hV : ContDiff ℝ 1 V := b.contDiff.smul hG
  have hb x (hx : R+2 < ‖x‖) : b x = 0 := by
    apply b.zero_of_le_dist
    simpa [b, dist_zero_right] using hx.le
  have hUz x (hx : R+2 < ‖x‖) : U x = 0 := by simp [U, hb x hx]
  have hVz x (hx : R+2 < ‖x‖) : V x = 0 := by simp [V, hb x hx]
  have hUi : Integrable (fun x => (fderiv ℝ U x).det) := by
    apply (det_continuous hU).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) (R+2)) Metric.isClosed_closedBall
    intro x hx
    have hh : R+2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp [derivative_zero_off hUz hh, det_formula]
  have hVi : Integrable (fun x => (fderiv ℝ V x).det) := by
    apply (det_continuous hV).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) (R+2)) Metric.isClosed_closedBall
    intro x hx
    have hh : R+2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp [derivative_zero_off hVz hh, det_formula]
  have hdiff : (∫ x in B, (fderiv ℝ U x).det - (fderiv ℝ V x).det) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub hUi hVi,
      compact_jacobian_zero U hU (R+2) hUz, compact_jacobian_zero V hV (R+2) hVz, sub_self]
    intro x hx
    have hh : R < ‖x‖ := by
      have hle : R+1 ≤ ‖x‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
      linarith
    have hN : ∀ᶠ y in 𝓝 x, R < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hh
    have huv : U =ᶠ[𝓝 x] V := hN.mono (fun y hy => by simp [U, V, heq y hy])
    simp [huv.fderiv_eq]
  rw [integral_sub hUi.integrableOn hVi.integrableOn, sub_eq_zero] at hdiff
  have hloc x (hx : x ∈ B) : fderiv ℝ U x = fderiv ℝ F x ∧
      fderiv ℝ V x = fderiv ℝ G x := by
    have hn : ∀ᶠ y in 𝓝 x, y ∈ B := Metric.isOpen_ball.mem_nhds hx
    have hbx (y : Plane) (hy : y ∈ B) : b y = 1 :=
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hu : U =ᶠ[𝓝 x] F := hn.mono (fun y hy => by simp [U, hbx y hy])
    have hv : V =ᶠ[𝓝 x] G := hn.mono (fun y hy => by simp [V, hbx y hy])
    exact ⟨hu.fderiv_eq, hv.fderiv_eq⟩
  have hB : MeasurableSet B := measurableSet_ball
  have hinner : 0 ≤ ∫ x in B, (fderiv ℝ F x).det := by
    rw [setIntegral_congr_fun hB (fun x hx => congrArg ContinuousLinearMap.det (hloc x hx).1.symm),
      hdiff]
    exact setIntegral_nonneg hB (fun x hx => by rw [(hloc x hx).2]; exact hpos x)
  have houter : 0 ≤ ∫ x in Bᶜ, (fderiv ℝ F x).det := by
    apply setIntegral_nonneg hB.compl
    intro x hx
    apply hFpos
    have hle : R+1 ≤ ‖x‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    linarith
  rw [← integral_add_compl hB hint]
  exact add_nonneg hinner houter

private noncomputable def splice (x : ℝ) : ℝ :=
  ∫ t in 0..x, Real.smoothTransition t

private theorem splice_deriv (x : ℝ) :
    HasDerivAt splice (Real.smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt

private theorem splice_contDiff : ContDiff ℝ 2 splice := by
  change ContDiff ℝ (1+1) splice
  rw [contDiff_succ_iff_deriv, show deriv splice = Real.smoothTransition from
    funext (fun x => (splice_deriv x).deriv)]
  exact ⟨fun x => (splice_deriv x).differentiableAt, by simp, Real.smoothTransition.contDiff⟩

private theorem splice_grad {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (p : Plane →L[ℝ] ℝ) (c : ℝ) (x : Plane) :
    fderiv ℝ (fun y => splice (g y - p y - c) + p y) x =
      Real.smoothTransition (g x - p x - c) • (fderiv ℝ g x - p) + p := by
  exact (((splice_deriv _).comp_hasFDerivAt x
    ((((hg.differentiable (by simp) x).hasFDerivAt).sub p.hasFDerivAt).sub_const c)).add
    p.hasFDerivAt).fderiv

private abbrev LiftedPlane := Plane × ℝ

private theorem positive_cone_functional (C : Set LiftedPlane)
    (hc : IsClosed C) (hcv : Convex ℝ C) (hzero : 0 ∈ C)
    (hscale : ∀ z ∈ C, ∀ t : ℝ, 0 < t → t • z ∈ C)
    (hpoint : ∀ z ∈ C, -z ∈ C → z = 0) :
    ∃ L : LiftedPlane →L[ℝ] ℝ, ∀ z ∈ C, z ≠ 0 → 0 < L z := by
  classical
  let S := C ∩ Metric.sphere (0 : LiftedPlane) 1
  have hcompact : IsCompact S := (isCompact_sphere (0 : LiftedPlane) 1).of_isClosed_subset
    (hc.inter Metric.isClosed_sphere) inter_subset_right
  have hsep (a : S) : ∃ L : LiftedPlane →L[ℝ] ℝ,
      0 < L a ∧ ∀ z ∈ C, 0 ≤ L z := by
    have ha0 : (a : LiftedPlane) ≠ 0 := by
      intro he
      have hh := a.property.2
      rw [he, Metric.mem_sphere, dist_self] at hh
      norm_num at hh
    have hna : -(a : LiftedPlane) ∉ C :=
      fun ha => ha0 (hpoint a a.property.1 ha)
    obtain ⟨L, u, hau, hu⟩ := geometric_hahn_banach_point_closed hcv hc hna
    have hu0 : u < 0 := by simpa using hu 0 hzero
    refine ⟨L, ?_, ?_⟩
    · rw [map_neg] at hau
      linarith
    · intro z hz
      by_contra! hn
      have ht : 0 < (u-1)/L z := div_pos_of_neg_of_neg (by linarith) hn
      have hh := hu _ (hscale z hz _ ht)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at hh
      linarith
  choose L hLpos hLnonneg using hsep
  let U (a : S) := {z : LiftedPlane | 0 < L a z}
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover U
    (fun a => isOpen_lt continuous_const (L a).continuous) (by
      intro a ha
      exact mem_iUnion.mpr ⟨⟨a,ha⟩, hLpos ⟨a,ha⟩⟩)
  refine ⟨∑ a ∈ I, L a, ?_⟩
  intro z hz hzne
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  let w := ‖z‖⁻¹ • z
  have hw : w ∈ S := by
    refine ⟨hscale z hz _ (inv_pos.mpr hn), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), hn.ne']
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hI hw)
  obtain ⟨haI, hwa⟩ := mem_iUnion.mp ha
  have ha' : 0 < L a z := by
    change 0 < L a (‖z‖⁻¹ • z) at hwa
    rw [map_smul, smul_eq_mul] at hwa
    exact pos_of_mul_pos_right hwa (inv_pos.mpr hn).le
  rw [ContinuousLinearMap.sum_apply]
  exact Finset.sum_pos' (fun b _ => hLnonneg b z hz) ⟨a, haI, ha'⟩

private def RayBound (g : Plane → ℝ) (x v : Plane) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, g (x + t • v) ≤ t*d + C

private theorem line_convex {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (R : ℝ)
    (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v)
    (x v : Plane) {S : Set ℝ} (hS : Convex ℝ S)
    (hline : ∀ t ∈ S, R < ‖x + t • v‖) :
    ConvexOn ℝ S (fun t => g (x + t • v)) := by
  apply convexOn_of_deriv2_nonneg' hS
  · exact fun t _ => (line_derivative hg x v t).differentiableAt.differentiableWithinAt
  · simp_rw [funext (fun t => (line_derivative hg x v t).deriv)]
    exact fun t _ => (line_second hg x v t).differentiableAt.differentiableWithinAt
  · intro t ht
    change 0 ≤ deriv (deriv (fun s => g (x + s • v))) t
    rw [funext (fun s => (line_derivative hg x v s).deriv), (line_second hg x v t).deriv]
    by_cases hv : v = 0
    · simp [hv]
    exact (hp _ (hline t ht) v hv).le

private theorem ray_derivative_bound {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (R : ℝ) (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v)
    (x v : Plane) (d a : ℝ) (hline : ∀ t ≥ a, R < ‖x + t • v‖)
    (hb : RayBound g x v d) (t : ℝ) (ht : a ≤ t) :
    fderiv ℝ g (x + t • v) v ≤ d := by
  by_contra! hn
  obtain ⟨C, hC⟩ := hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  let m := fderiv ℝ g (x + t • v) v
  obtain ⟨u, hu⟩ := exists_gt (max (max T t)
    ((C + m*t - g (x + t • v))/(m-d)))
  have huT : T ≤ u := by
    exact ((le_max_left T t).trans (le_max_left _ _)).trans hu.le
  have hut : t < u := ((le_max_right T t).trans (le_max_left _ _)).trans_lt hu
  have hv := (line_convex hg R hp x v (convex_Ici a) hline).le_slope_of_hasDerivAt
    ht (ht.trans hut.le) hut (line_derivative hg x v t)
  rw [slope_def_field] at hv
  have hlow := (le_div_iff₀ (sub_pos.mpr hut)).mp hv
  have hup := hT u huT
  have hstrict := (div_lt_iff₀ (sub_pos.mpr hn)).mp ((le_max_right _ _).trans_lt hu)
  dsimp [m] at hstrict
  nlinarith

private theorem ray_bound_of_derivative {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (x v : Plane) (d a : ℝ)
    (h : ∀ t ≥ a, fderiv ℝ g (x + t • v) v ≤ d) :
    RayBound g x v d := by
  refine ⟨g (x + a • v)-a*d, eventually_atTop.mpr ⟨a, fun t ht => ?_⟩⟩
  have hm : MonotoneOn (fun s => s*d-g (x + s • v)) (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (by fun_prop : Continuous (fun s => s*d-g (x+s • v))).continuousOn
    · exact fun z _ => (((hasDerivAt_id z).mul_const d).sub
        (line_derivative hg x v z)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hd : HasDerivAt (fun s => s*d-g (x+s • v))
          (1*d-fderiv ℝ g (x+z • v) v) z :=
        ((hasDerivAt_id z).mul_const d).sub (line_derivative hg x v z)
      rw [hd.deriv]
      simp only [one_mul]
      exact sub_nonneg.mpr (h z (interior_subset hz))
  have hmem : a ∈ Ici a := by exact le_refl a
  have hh := hm hmem ht ht
  linarith

private def pairing (v w : Plane) : ℝ := v 0 * w 0 + v 1 * w 1

private theorem pairing_pos (v : Plane) (hv : v ≠ 0) : 0 < pairing v v := by
  by_contra! hn
  have h0 : v 0 = 0 := by unfold pairing at hn; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by unfold pairing at hn; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hv
  ext i
  fin_cases i <;> assumption

private def outsideHalfspace (R : ℝ) (n : Plane) : Set Plane :=
  {x | R * (|n 0| + |n 1|) < pairing n x}

private theorem halfspace_outside {R : ℝ} (hR : 0 ≤ R) {n x : Plane}
    (hx : x ∈ outsideHalfspace R n) : R < ‖x‖ := by
  by_contra! hn
  have h0 := ((pi_norm_le_iff_of_nonneg hR).mp hn) 0
  have h1 := ((pi_norm_le_iff_of_nonneg hR).mp hn) 1
  rw [Real.norm_eq_abs] at h0 h1
  have hb i (hi : |x i| ≤ R) : n i * x i ≤ |n i| * R := by
    calc
      _ ≤ |n i * x i| := le_abs_self _
      _ = |n i| * |x i| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  dsimp [outsideHalfspace, pairing] at hx
  linarith [hb 0 h0, hb 1 h1]

private theorem halfspace_convex (R : ℝ) (n : Plane) : Convex ℝ (outsideHalfspace R n) := by
  intro x hx y hy a b ha hb hab
  change _ < pairing n (a • x + b • y)
  have h₁ : a * (R * (|n 0| + |n 1|)) ≤ a * pairing n x :=
    mul_le_mul_of_nonneg_left hx.le ha
  have h₂ : b * (R * (|n 0| + |n 1|)) ≤ b * pairing n y :=
    mul_le_mul_of_nonneg_left hy.le hb
  have hor : 0 < a ∨ 0 < b := by
    rcases lt_or_ge 0 a with h | h
    · exact Or.inl h
    · right
      linarith
  have he : pairing n (a • x + b • y) = a * pairing n x + b * pairing n y := by
    simp [pairing, Pi.add_apply, Pi.smul_apply]
    ring
  rw [he]
  have hh : a * (R * (|n 0| + |n 1|)) + b * (R * (|n 0| + |n 1|)) =
      R * (|n 0| + |n 1|) := by rw [← add_mul, hab, one_mul]
  rcases hor with h | h
  · linarith [mul_lt_mul_of_pos_left hx h]
  · linarith [mul_lt_mul_of_pos_left hy h]

private theorem shifted_rayBound {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v)
    (x y v : Plane) (d : ℝ) (hb : RayBound g y v d) : RayBound g x v d := by
  by_cases hv : v = 0
  · subst v
    obtain ⟨C, hC⟩ := hb
    exact ⟨C+g x-g y, hC.mono (fun t ht => by simp only [smul_zero, add_zero] at ht ⊢; linarith)⟩
  let A := R * (|v 0| + |v 1|)
  let q := pairing v v
  have hq : 0 < q := pairing_pos v hv
  obtain ⟨u, hu⟩ := exists_gt ((A - pairing v (2 • x - y)) / q)
  let z := 2 • x - y + u • v
  have hz : z ∈ outsideHalfspace R v := by
    change A < pairing v z
    have he : pairing v z = pairing v (2 • x - y) + u*q := by
      simp [z, q, pairing, Pi.add_apply, Pi.smul_apply]
      ring
    rw [he]
    linarith [(div_lt_iff₀ hq).mp hu]
  have hy : ∀ᶠ t : ℝ in atTop, y + (2*t-u) • v ∈ outsideHalfspace R v := by
    refine eventually_atTop.mpr ⟨((A-pairing v y)/q + u)/2+1, fun t ht => ?_⟩
    have hd : (A-pairing v y)/q < 2*t-u := by linarith
    have he : pairing v (y + (2*t-u) • v) = pairing v y + (2*t-u)*q := by
      simp [pairing, q, Pi.add_apply, Pi.smul_apply]
      ring
    change A < pairing v (y + (2*t-u) • v)
    rw [he]
    linarith [(div_lt_iff₀ hq).mp hd]
  obtain ⟨C, hC⟩ := hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  have hc : ConvexOn ℝ (outsideHalfspace R v) g :=
    convex_where_second_nonneg hg (halfspace_convex R v) fun x hx w => by
      by_cases hw : w = 0
      · simp [hw]
      exact (hp x (halfspace_outside hR hx) w hw).le
  refine ⟨(g z - u*d+C)/2, ?_⟩
  filter_upwards [hy, eventually_ge_atTop ((T+u)/2)] with t ht ht'
  have hh := hc.2 hz ht (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  have he : (1/2 : ℝ) • z + (1/2 : ℝ) • (y + (2*t-u) • v) = x+t • v := by
    dsimp [z]
    module
  rw [he] at hh
  have hb := hT (2*t-u) (by linarith)
  simp only [smul_eq_mul] at hh
  linarith

private theorem common_halfspace_normal (v w : Plane) :
    ∃ n : Plane, n ≠ 0 ∧ 0 ≤ pairing n v ∧ 0 ≤ pairing n w := by
  let perp (u : Plane) : Plane := Pi.single 0 (-u 1) + Pi.single 1 (u 0)
  have hp u : pairing (perp u) u = 0 := by simp [pairing, perp]; ring
  have hnp u (hu : u ≠ 0) : perp u ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    apply hu
    ext i
    fin_cases i
    · simpa [perp] using h1
    · simpa [perp] using h0
  by_cases hv : v = 0
  · subst v
    by_cases hw : w = 0
    · subst w
      refine ⟨Pi.single 0 1, ?_, by simp [pairing], by simp [pairing]⟩
      intro he
      have hh := congrFun he 0
      simp at hh
    · exact ⟨perp w, hnp w hw, by simp [pairing], (hp w).ge⟩
  · by_cases hn : 0 ≤ pairing (perp v) w
    · exact ⟨perp v, hnp v hv, (hp v).ge, hn⟩
    · have hneg (w : Plane) : pairing (-perp v) w = -pairing (perp v) w := by
        simp [pairing, Pi.neg_apply]; ring
      exact ⟨-perp v, neg_ne_zero.mpr (hnp v hv), by rw [hneg, hp]; simp,
        by rw [hneg]; linarith⟩

private theorem halfspace_nonempty {n : Plane} (R : ℝ) (hn : n ≠ 0) :
    (outsideHalfspace R n).Nonempty := by
  have hp := pairing_pos n hn
  obtain ⟨t, ht⟩ := exists_gt (R * (|n 0| + |n 1|) / pairing n n)
  refine ⟨t • n, ?_⟩
  change _ < pairing n (t • n)
  have he : pairing n (t • n) = t * pairing n n := by
    simp [pairing, Pi.smul_apply]
    ring
  rw [he]
  exact (div_lt_iff₀ hp).mp ht

private theorem ray_halfspace {R : ℝ} {n x v : Plane} {t : ℝ}
    (hx : x ∈ outsideHalfspace R n) (h : 0 ≤ t * pairing n v) :
    x + t • v ∈ outsideHalfspace R n := by
  change _ < pairing n (x + t • v)
  have he : pairing n (x+t • v) = pairing n x + t * pairing n v := by
    simp [pairing, Pi.smul_apply, Pi.add_apply]
    ring
  rw [he]
  exact lt_add_of_lt_of_nonneg hx h

private theorem rayCone_convex (g : Plane → ℝ) (hg : ContDiff ℝ 2 g) (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v) :
    Convex ℝ {z : LiftedPlane | RayBound g 0 z.1 z.2} := by
  rintro ⟨v,d⟩ hv ⟨w,e⟩ hw a b ha hb hab
  obtain ⟨n, hn, hnv, hnw⟩ := common_halfspace_normal v w
  obtain ⟨x, hx⟩ := halfspace_nonempty R hn
  obtain ⟨A, hA⟩ := shifted_rayBound hg R hR hp x 0 v d hv
  obtain ⟨B, hB⟩ := shifted_rayBound hg R hR hp x 0 w e hw
  change RayBound g 0 (a • v+b • w) (a*d+b*e)
  apply shifted_rayBound hg R hR hp 0 x
  refine ⟨a*A+b*B, ?_⟩
  filter_upwards [hA, hB, eventually_ge_atTop (0 : ℝ)] with t htA htB ht
  have hc := convex_where_second_nonneg hg (halfspace_convex R n) (fun y hy u => by
    by_cases hu : u = 0
    · simp [hu]
    exact (hp _ (halfspace_outside hR hy) u hu).le)
  have h := hc.2 (ray_halfspace hx (mul_nonneg ht hnv)) (ray_halfspace hx (mul_nonneg ht hnw))
    ha hb hab
  have hx' : a • (x+t • v) + b • (x+t • w) = x+t • (a • v+b • w) := by
    rw [show b = 1-a by linarith]
    module
  rw [hx'] at h
  simp only [smul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left htA ha, mul_le_mul_of_nonneg_left htB hb]

private theorem rayBound_zero {g : Plane → ℝ} {d : ℝ} : RayBound g 0 0 d ↔ 0 ≤ d := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra! h
    obtain ⟨T,hT⟩ := eventually_atTop.mp hC
    obtain ⟨t,ht⟩ := exists_gt (max T ((g 0-C)/d))
    have ht' := hT t ((le_max_left _ _).trans ht.le)
    simp only [smul_zero, add_zero] at ht'
    have hh := (div_lt_iff_of_neg h).mp ((le_max_right _ _).trans_lt ht)
    linarith
  · intro hd
    exact ⟨g 0, (eventually_ge_atTop (0 : ℝ)).mono
      (fun t ht => by simpa using add_le_add_right (mul_nonneg ht hd) (g 0))⟩

private theorem rayCone_pointed (g : Plane → ℝ) (hg : ContDiff ℝ 2 g)
    (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v)
    (z : LiftedPlane) (hz : RayBound g 0 z.1 z.2) (hnz : RayBound g 0 (-z.1) (-z.2)) :
    z = 0 := by
  rcases z with ⟨v,d⟩
  by_cases hv : v = 0
  · subst v
    simp only [Prod.fst, Prod.snd, neg_zero, rayBound_zero] at hz hnz
    simp [show d = 0 by linarith]
  obtain ⟨n, hn, hnv, hnneg⟩ := common_halfspace_normal v (-v)
  have hneg : pairing n (-v) = -pairing n v := by simp [pairing, Pi.neg_apply]; ring
  have hnv' : pairing n v = 0 := by rw [hneg] at hnneg; linarith
  obtain ⟨x, hx⟩ := halfspace_nonempty R hn
  have hline (t : ℝ) : R < ‖x+t • v‖ :=
    halfspace_outside hR (ray_halfspace hx (by simp [hnv']))
  have hline' (t : ℝ) : R < ‖x+t • -v‖ :=
    halfspace_outside hR (ray_halfspace hx (by simp [hneg, hnv']))
  have h0 := ray_derivative_bound hg R hp x (-v) (-d) 0 (fun t _ => hline' t)
    (shifted_rayBound hg R hR hp x 0 (-v) (-d) hnz) 0 le_rfl
  have h1 := ray_derivative_bound hg R hp x v d 0 (fun t _ => hline t)
    (shifted_rayBound hg R hR hp x 0 v d hz) 1 zero_le_one
  have hstrict : StrictMonoOn (fun t : ℝ => fderiv ℝ g (x+t • v) v) univ := by
    apply strictMonoOn_of_deriv_pos convex_univ
    · have hc := (first_contDiff hg).continuous
      exact ((hc.comp (by fun_prop : Continuous (fun t : ℝ => x+t • v))).clm_apply
        continuous_const).continuousOn
    · intro t _
      rw [(line_second hg x v t).deriv]
      exact hp _ (hline t) v hv
  have h01 := hstrict (mem_univ 0) (mem_univ 1) zero_lt_one
  simp only [zero_smul, add_zero, map_neg] at h0 h01
  linarith

private theorem coercive_tilt (g : Plane → ℝ) (hg : ContDiff ℝ 2 g)
    (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v) :
    ∃ p : Plane →L[ℝ] ℝ, ∀ c : ℝ, ∃ T ≥ R, ∀ x, T < ‖x‖ → c < g x - p x := by
  classical
  let C : Set LiftedPlane := {z | RayBound g 0 z.1 z.2}
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Plane) (R+1)).exists_bound_of_continuousOn
    (first_contDiff hg).continuous.continuousOn
  have hline (v : Plane) (a : ℝ) (ha : 0 < a) (hao : R < ‖a • v‖) :
      ∀ t ≥ a, R < ‖(0 : Plane) + t • v‖ := by
    intro t ht
    simpa only [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans_le ht)] using
      (show R < t * ‖v‖ from
        (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ha] using hao :
          R < a * ‖v‖).trans_le (mul_le_mul_of_nonneg_right ht (norm_nonneg v)))
  have hsmall (v : Plane) (hv : v ≠ 0) :
      0 < (R+1)/‖v‖ ∧ ‖((R+1)/‖v‖) • v‖ = R+1 := by
    have hn := norm_pos_iff.mpr hv
    have hpos : 0 < (R+1)/‖v‖ := div_pos (by linarith) hn
    exact ⟨hpos, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, div_mul_cancel₀ _ hn.ne']⟩
  let K (a : Ioi (0 : ℝ)) : Set LiftedPlane :=
    {z | ‖(a : ℝ) • z.1‖ ≤ R ∨ fderiv ℝ g ((a : ℝ) • z.1) z.1 ≤ z.2}
  have heq : C = {z : LiftedPlane | -M * ‖z.1‖ ≤ z.2} ∩ ⋂ a, K a := by
    ext ⟨v,d⟩
    change RayBound g 0 v d ↔ -M * ‖v‖ ≤ d ∧ (v,d) ∈ ⋂ a, K a
    rw [mem_iInter]
    constructor
    · intro hb
      have hd (a : ℝ) (ha : 0 < a) (hao : R < ‖a • v‖) :
          fderiv ℝ g (a • v) v ≤ d := by
        simpa only [zero_add] using ray_derivative_bound hg R hp 0 v d a
          (hline v a ha hao) hb a le_rfl
      refine ⟨?_, fun a => ?_⟩
      · by_cases hv : v = 0
        · subst v
          simpa using rayBound_zero.mp hb
        obtain ⟨ha, hn⟩ := hsmall v hv
        let a := (R+1)/‖v‖
        have hmem : a • v ∈ Metric.sphere (0 : Plane) (R+1) := by
          simpa [Metric.mem_sphere, dist_zero_right, a] using hn
        have hnorm := (fderiv ℝ g (a • v)).le_opNorm v
        have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_right (hM _ hmem) (norm_nonneg v))
        have hle := (abs_le.mp (by simpa [Real.norm_eq_abs] using hnorm' :
          |fderiv ℝ g (a • v) v| ≤ M * ‖v‖)).1
        exact (by simpa [neg_mul] using hle : -M * ‖v‖ ≤ _).trans
          (hd a ha (by change R < ‖a • v‖; rw [show ‖a • v‖ = R+1 from hn]; linarith))
      · change ‖(a : ℝ) • v‖ ≤ R ∨ fderiv ℝ g ((a : ℝ) • v) v ≤ d
        exact (le_or_gt ‖(a : ℝ) • v‖ R).imp_right (hd a a.property)
    · rintro ⟨hd, hh⟩
      by_cases hv : v = 0
      · subst v
        exact rayBound_zero.mpr (by simpa using hd)
      let a := (R+1)/‖v‖
      obtain ⟨ha, hn⟩ := hsmall v hv
      have hout : R < ‖a • v‖ := by rw [show ‖a • v‖ = R+1 from hn]; linarith
      apply ray_bound_of_derivative hg 0 v d a
      intro t ht
      have hpos : 0 < t := ha.trans_le ht
      have htout := hline v a ha hout t ht
      have hh' := hh ⟨t, hpos⟩
      change ‖t • v‖ ≤ R ∨ fderiv ℝ g (t • v) v ≤ d at hh'
      simpa only [zero_add] using hh'.resolve_left (by simpa only [zero_add] using htout.not_ge)
  have hclosed : IsClosed C := by
    rw [heq]
    have hcont := (first_contDiff hg).continuous
    apply (isClosed_le (by fun_prop) continuous_snd).inter
    apply isClosed_iInter
    intro a
    change IsClosed ({z : LiftedPlane | ‖(a : ℝ) • z.1‖ ≤ R} ∪
      {z : LiftedPlane | fderiv ℝ g ((a : ℝ) • z.1) z.1 ≤ z.2})
    have hnorm : Continuous (fun z : LiftedPlane => ‖(a : ℝ) • z.1‖) := by fun_prop
    have hder : Continuous (fun z : LiftedPlane => fderiv ℝ g ((a : ℝ) • z.1) z.1) :=
      (hcont.comp (by fun_prop : Continuous (fun z : LiftedPlane => (a : ℝ) • z.1))).clm_apply
        continuous_fst
    exact (isClosed_le hnorm continuous_const).union (isClosed_le hder continuous_snd)
  have hscale : ∀ z ∈ C, ∀ t : ℝ, 0 < t → t • z ∈ C := by
    rintro ⟨v,d⟩ ⟨B,hB⟩ t ht
    obtain ⟨T,hT⟩ := eventually_atTop.mp hB
    refine ⟨B, eventually_atTop.mpr ⟨T/t, fun s hs => ?_⟩⟩
    have hh := hT (s*t) ((div_le_iff₀ ht).mp hs)
    simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul, mul_assoc] using hh
  obtain ⟨L,hL⟩ := positive_cone_functional C hclosed (rayCone_convex g hg R hR hp)
    (rayBound_zero.mpr le_rfl) hscale (rayCone_pointed g hg R hR hp)
  let q := L (0,1)
  have hq : 0 < q := hL (0,1) (rayBound_zero.mpr zero_le_one) (by simp)
  let p : Plane →L[ℝ] ℝ := (-q⁻¹) • L.comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have hpL (v : Plane) : L (v, p v) = 0 := by
    have he : (v,p v) = (v,0) + (p v) • ((0 : Plane), (1 : ℝ)) := by
      simp [Prod.mk_add_mk, Prod.smul_mk]
    rw [he, map_add, map_smul]
    change L (v,0) + ((-q⁻¹) * L (v,0)) * q = 0
    field_simp [hq.ne']
    ring
  refine ⟨p, fun c => ?_⟩
  let S := Metric.sphere (0 : Plane) 1
  let U (t : ℝ) : Set Plane := {v | R < t ∧ c < g (t • v) - p (t • v) ∧
    p v < fderiv ℝ g (t • v) v}
  have ho (t : ℝ) : IsOpen (U t) := by
    have hcont := (first_contDiff hg).continuous
    change IsOpen ({v : Plane | R < t} ∩
      ({v : Plane | c < g (t • v) - p (t • v)} ∩ {v : Plane | p v < fderiv ℝ g (t • v) v}))
    exact (isOpen_lt continuous_const continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt p.continuous (by fun_prop)))
  have hc (v : Plane) (hv : v ∈ S) : v ∈ ⋃ t, U t := by
    have hn : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv
    have hne : v ≠ 0 := by intro h; simp [h] at hn
    have hnorm (t : ℝ) (ht : R < t) : R < ‖(0 : Plane) + t • v‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (hR.trans_lt ht), hn] using ht
    have hnC : ¬ RayBound g 0 v (p v) := by
      intro h
      have hh := hL (v,p v) h (by simp [hne])
      rw [hpL] at hh
      exact (lt_irrefl 0) hh
    have hex : ∃ a > R, p v < fderiv ℝ g (a • v) v := by
      by_contra! hh
      apply hnC
      exact ray_bound_of_derivative hg 0 v (p v) (R+1)
        (fun t ht => by simpa using hh t (by linarith))
    obtain ⟨a, ha, ha'⟩ := hex
    let m := fderiv ℝ g (a • v) v
    obtain ⟨t, ht⟩ := exists_gt (max a ((c + m*a - g (a • v))/(m-p v)))
    have hat : a < t := (le_max_left _ _).trans_lt ht
    have htR := ha.trans hat
    have hconv := line_convex hg R hp 0 v (convex_Ioi R) hnorm
    have hs := hconv.le_slope_of_hasDerivAt ha htR hat (line_derivative hg 0 v a)
    have hs' := hconv.slope_le_of_hasDerivAt ha htR hat (line_derivative hg 0 v t)
    simp only [zero_add] at hs hs'
    rw [slope_def_field] at hs hs'
    have hval := (le_div_iff₀ (sub_pos.mpr hat)).mp hs
    have hgrowth := (div_lt_iff₀ (sub_pos.mpr ha')).mp ((le_max_right _ _).trans_lt ht)
    apply mem_iUnion.mpr
    refine ⟨t, htR, ?_, ha'.trans_le (hs.trans hs')⟩
    rw [map_smul, smul_eq_mul]
    dsimp [m] at hgrowth
    nlinarith
  obtain ⟨I,hI⟩ := (isCompact_sphere (0 : Plane) 1).elim_finite_subcover U ho hc
  let T := R+1+∑ t ∈ I, max 0 t
  have hT : R ≤ T := by
    have hs : 0 ≤ ∑ t ∈ I, max 0 t := Finset.sum_nonneg fun _ _ => le_max_left _ _
    dsimp [T]
    linarith
  refine ⟨T,hT,fun x hx => ?_⟩
  have hnx : 0 < ‖x‖ := hR.trans_lt (hT.trans_lt hx)
  let v := ‖x‖⁻¹ • x
  have hn : ‖v‖ = 1 := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), hnx.ne']
  have hv : v ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hn
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hI hv)
  obtain ⟨htI, htv⟩ := mem_iUnion.mp ht
  have htT : t ≤ T := by
    have hs : max 0 t ≤ ∑ s ∈ I, max 0 s :=
      Finset.single_le_sum (fun s _ => le_max_left 0 s) htI
    dsimp [T]
    linarith [le_max_right 0 t]
  rcases htv with ⟨htR, htval, htder⟩
  have hline' (r : ℝ) (hr : R < r) : R < ‖(0 : Plane) + r • v‖ := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (hR.trans_lt hr), hn] using hr
  have hs := (line_convex hg R hp 0 v (convex_Ioi R) hline').le_slope_of_hasDerivAt
    htR (hT.trans_lt hx) (htT.trans_lt hx) (line_derivative hg 0 v t)
  simp only [zero_add] at hs
  rw [slope_def_field] at hs
  have hs' := (le_div_iff₀ (sub_pos.mpr (htT.trans_lt hx))).mp hs
  have htt := mul_pos (sub_pos.mpr htder) (sub_pos.mpr (htT.trans_lt hx))
  have he : ‖x‖ • v = x := by simp [v, smul_smul, hnx.ne']
  rw [← he, map_smul, smul_eq_mul]
  rw [map_smul, smul_eq_mul] at htval
  nlinarith

private theorem mass_of_exterior_definite (g : Plane → ℝ) (hg : ContDiff ℝ 2 g)
    (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ x, R < ‖x‖ → ∀ v, v ≠ 0 → 0 < second g x v v)
    (hdet : ∀ x, R < ‖x‖ → 0 < (hessian g x).det)
    (hint : Integrable (fun x => (hessian g x).det)) :
    0 ≤ ∫ x, (hessian g x).det := by
  obtain ⟨p, hp'⟩ := coercive_tilt g hg R hR hp
  let k := fun x => g x - p x
  have hk : ContDiff ℝ 2 k := hg.sub p.contDiff
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    hk.continuous.continuousOn
  let c := M+1
  let h := fun x => splice (k x-c) + p x
  have hh : ContDiff ℝ 2 h := (splice_contDiff.comp (hk.sub contDiff_const)).add p.contDiff
  obtain ⟨T, hT, hbig⟩ := hp' (c+1)
  have hsame x (hx : T < ‖x‖) : grad g x = grad h x := by
    have hle := hbig x hx
    ext i
    change fderiv ℝ g x (Pi.single i 1) = fderiv ℝ h x (Pi.single i 1)
    rw [show fderiv ℝ h x = _ from splice_grad hg p c x,
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  have hsecond x (v : Plane) : 0 ≤ second h x v v := by
    let s := k x-c
    have hdk : HasFDerivAt (fun y => k y-c) (fderiv ℝ g x-p) x :=
      (((hg.differentiable (by simp) x).hasFDerivAt).sub p.hasFDerivAt).sub_const c
    have hst := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s
    have hd := ((hst.hasDerivAt.comp_hasFDerivAt x hdk).smul
      (((first_contDiff hg).differentiable (by simp) x).hasFDerivAt.sub
        (hasFDerivAt_const p x))).add (hasFDerivAt_const p x)
    have heq : fderiv ℝ h = fun y =>
        Real.smoothTransition (k y-c) • (fderiv ℝ g y-p) + p :=
      funext (splice_grad hg p c)
    have hformula : second h x v v =
        Real.smoothTransition s * second g x v v +
          deriv Real.smoothTransition s * ((fderiv ℝ g x-p) v)^2 := by
      unfold second
      rw [heq]
      have hd' := hd.fderiv
      change fderiv ℝ (fun y => Real.smoothTransition (k y-c) •
        (fderiv ℝ g y-p) + p) x = _ at hd'
      rw [hd']
      simp [s, smul_eq_mul]
      ring
    rw [hformula]
    have hterm : 0 ≤ deriv Real.smoothTransition s * ((fderiv ℝ g x-p) v)^2 :=
      mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) (sq_nonneg _)
    apply add_nonneg _ hterm
    by_cases hx : R < ‖x‖
    · apply mul_nonneg (Real.smoothTransition.nonneg _)
      by_cases hv : v = 0
      · simp [hv]
      exact (hp x hx v hv).le
    · have hx' : x ∈ Metric.closedBall (0 : Plane) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt hx
      have hb := (le_abs_self (k x)).trans (by simpa [Real.norm_eq_abs] using hM x hx')
      have hs : s ≤ 0 := by dsimp [s, c]; linarith
      rw [Real.smoothTransition.zero_of_nonpos hs, zero_mul]
  have result := replacement_mass (grad g) (grad h) (grad_contDiff hg) (grad_contDiff hh)
    T (hR.trans hT) hsame
    (fun x => by rw [grad_det hh]; exact det_nonnegative_of_second hh x (hsecond x))
    (fun x hx => by rw [grad_det hg]; exact (hdet x (hT.trans_lt hx)).le)
    (by simpa only [grad_det hg] using hint)
  simpa only [grad_det hg] using result

private theorem exterior_nonnegative_mass (g : Plane → ℝ) (hg : ContDiff ℝ 2 g)
    (R : ℝ) (hR : 0 ≤ R) (hpos : ∀ x, R < ‖x‖ → 0 < (hessian g x).det)
    (hint : Integrable (fun x => (hessian g x).det)) :
    0 ≤ ∫ x, (hessian g x).det := by
  rcases exterior_sign hg R hR hpos with hs | hs
  · exact mass_of_exterior_definite g hg R hR
      (fun x hx => quadratic_definite hg x (hs x hx) (hpos x hx)) hpos hint
  · have hng : ContDiff ℝ 2 (-g) := hg.neg
    have hdet x : (hessian (-g) x).det = (hessian g x).det := by
      rw [hessian_neg hg, Matrix.det_fin_two, Matrix.det_fin_two]
      simp
    have hpos' x (hx : R < ‖x‖) : 0 < (hessian (-g) x).det := by rw [hdet]; exact hpos x hx
    have hdiag x (hx : R < ‖x‖) : 0 < hessian (-g) x 0 0 := by
      rw [hessian_neg hg]
      simpa using neg_pos.mpr (hs x hx)
    have hh := mass_of_exterior_definite (-g) hng R hR
      (fun x hx => quadratic_definite hng x (hdiag x hx) (hpos' x hx)) hpos'
      (by simpa only [hdet] using hint)
    simpa only [hdet] using hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292690.main) := by
  intro h
  obtain ⟨g, hg, hdet⟩ := h 2 (by norm_num) counterexample counterexample_continuous
  have heq : (fun x => (hessian g x).det) = counterexample := funext hdet
  have hnonneg := exterior_nonnegative_mass g hg 2 (by norm_num)
    (fun x hx => hdet x ▸ counterexample_positive hx)
    (heq.symm ▸ counterexample_integrable)
  rw [heq] at hnonneg
  exact (not_lt_of_ge hnonneg) counterexample_integral
