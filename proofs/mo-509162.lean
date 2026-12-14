import OMAStatements.S_mo_509162

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval Topology
open OMA.S_mo_509162

namespace OMA.FubiniObstruction

@[simp] private theorem radius_turn (p : Point) : sqRadius (turn p) = sqRadius p := by
  unfold sqRadius turn
  dsimp
  ring

@[simp] private theorem poly_turn (p : Point) : poly (turn p) = poly p := by
  unfold poly turn
  dsimp
  ring

private theorem radius_nonneg (p : Point) : 0 ≤ sqRadius p := by
  unfold sqRadius
  positivity

private theorem coords_of_radius_zero {p : Point} (h : sqRadius p = 0) :
    p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0 := by
  unfold sqRadius at h
  have hx : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hy : p.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hz : p.2.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem radius_deriv (x a b : ℝ) :
    HasDerivAt (fun t => sqRadius (t, a, b)) (2*x) x := by
  simpa [sqRadius, pow_one, mul_comm] using
    ((((hasDerivAt_id x).pow 2).add_const (a^2)).add_const (b^2))

private theorem monomial_deriv (x a b c e : ℝ) (m : ℕ)
    (h : sqRadius (x, a, b) ≠ 0) :
    HasDerivAt (fun t => t^m * c * sqRadius (t, a, b)^e)
      ((m : ℝ) * x^(m-1) * c * sqRadius (x, a, b)^e +
        2*e*x^(m+1)*c*sqRadius (x, a, b)^(e-1)) x := by
  have hm := (hasDerivAt_pow m x).mul_const c
  have hd := (radius_deriv x a b).rpow_const (p := e) (Or.inl h)
  have h' : HasDerivAt (fun t => t^m * c * sqRadius (t,a,b)^e)
      ((m : ℝ)*x^(m-1)*c*sqRadius (x,a,b)^e +
        x^m*c*((2*x)*e*sqRadius (x,a,b)^(e-1))) x :=
    hm.mul hd
  convert h' using 1
  rw [pow_succ]
  ring

private theorem fx_formula (x a b : ℝ) :
    dx f (x, a, b) =
      a*b*sqRadius (x, a, b)^(-(7 : ℝ)/2) -
        7*x^2*(a*b)*sqRadius (x, a, b)^(-(9 : ℝ)/2) := by
  by_cases h : sqRadius (x, a, b) = 0
  · obtain ⟨hx, ha, hb⟩ := coords_of_radius_zero h
    change x = 0 at hx
    change a = 0 at ha
    change b = 0 at hb
    subst x
    subst a
    subst b
    simp [dx, f, poly]
  · have he : -(7 : ℝ)/2 - 1 = -(9 : ℝ)/2 := by norm_num
    have hd := (monomial_deriv x a b (a*b) (-(7 : ℝ)/2) 1 h).deriv
    simp only [he, Nat.cast_one, Nat.reduceSub, Nat.reduceAdd, pow_zero, one_mul] at hd
    unfold dx f poly
    rw [show (fun t : ℝ => t * a * b * sqRadius (t, a, b)^(-(7 : ℝ)/2)) =
        (fun t : ℝ => t^1 * (a*b) * sqRadius (t, a, b)^(-(7 : ℝ)/2)) by
      funext t
      simp only [pow_one]
      ring]
    rw [hd]
    ring

private theorem fxx_formula (x a b : ℝ) :
    dx (dx f) (x, a, b) =
      -21*x*(a*b)*sqRadius (x, a, b)^(-(9 : ℝ)/2) +
        63*x^3*(a*b)*sqRadius (x, a, b)^(-(11 : ℝ)/2) := by
  by_cases h : sqRadius (x, a, b) = 0
  · obtain ⟨_, ha, hb⟩ := coords_of_radius_zero h
    change a = 0 at ha
    change b = 0 at hb
    subst a
    subst b
    have hzero (t : ℝ) : dx f (t, 0, 0) = 0 := by rw [fx_formula]; ring
    change deriv (fun t => dx f (t, 0, 0)) x = _
    simp [hzero]
  · have he₁ : -(7 : ℝ)/2 - 1 = -(9 : ℝ)/2 := by norm_num
    have he₂ : -(9 : ℝ)/2 - 1 = -(11 : ℝ)/2 := by norm_num
    have hd := ((monomial_deriv x a b (a*b) (-(7 : ℝ)/2) 0 h).sub
      ((monomial_deriv x a b (a*b) (-(9 : ℝ)/2) 2 h).const_mul 7)).deriv
    simp only [he₁, he₂, Nat.cast_zero, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd,
      pow_zero, pow_one, zero_mul, one_mul, zero_add] at hd
    change deriv (fun t => dx f (t, a, b)) x = _
    rw [show (fun t => dx f (t, a, b)) =
        (fun t => a*b*sqRadius (t, a, b)^(-(7 : ℝ)/2) -
          7*(t^2*(a*b)*sqRadius (t, a, b)^(-(9 : ℝ)/2))) by
      funext t
      rw [fx_formula]
      ring]
    change deriv ((fun t => a*b*sqRadius (t, a, b)^(-(7 : ℝ)/2)) -
      (fun t => 7*(t^2*(a*b)*sqRadius (t, a, b)^(-(9 : ℝ)/2)))) x = _
    rw [hd]
    ring

private theorem current_formula (x a b : ℝ) :
    HasDerivAt (fun t => currentX (t, a, b))
      (3*x^2*(a*b)^2*sqRadius (x, a, b)^(-(9 : ℝ)/2) -
        9*x^4*(a*b)^2*sqRadius (x, a, b)^(-(11 : ℝ)/2)) x := by
  by_cases h : sqRadius (x, a, b) = 0
  · obtain ⟨_, ha, hb⟩ := coords_of_radius_zero h
    change a = 0 at ha
    change b = 0 at hb
    subst a
    subst b
    simpa [currentX, poly] using (hasDerivAt_const x (0 : ℝ))
  · have he : -(9 : ℝ)/2 - 1 = -(11 : ℝ)/2 := by norm_num
    convert monomial_deriv x a b ((a*b)^2) (-(9 : ℝ)/2) 3 h using 1
    · funext t
      unfold currentX poly
      dsimp
      ring
    · simp only [he, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd]
      ring

private theorem current_dx (x a b : ℝ) :
    dx currentX (x, a, b) =
      3*x^2*(a*b)^2*sqRadius (x, a, b)^(-(9 : ℝ)/2) -
        9*x^4*(a*b)^2*sqRadius (x, a, b)^(-(11 : ℝ)/2) :=
  (current_formula x a b).deriv

private theorem dy_turn (u : Point → ℝ) (p : Point) :
    dy (u ∘ turn) p = dx u (turn p) := rfl

private theorem dz_turn (u : Point → ℝ) (p : Point) :
    dz (u ∘ turn ∘ turn) p = dx u (turn (turn p)) := rfl

private theorem dy_f : dy f = dx f ∘ turn := by
  have hf : f ∘ turn = f := by funext p; simp [f]
  funext p
  simpa only [hf, Function.comp_apply] using dy_turn f p

private theorem dz_f : dz f = dx f ∘ turn ∘ turn := by
  have hf : f ∘ turn ∘ turn = f := by funext p; simp [f]
  funext p
  simpa only [hf, Function.comp_apply] using dz_turn f p

private theorem dy_poly (p : Point) : dy poly p = dx poly (turn p) := by
  have hp : poly ∘ turn = poly := by funext p; simp
  simpa only [hp] using dy_turn poly p

private theorem dz_poly (p : Point) : dz poly p = dx poly (turn (turn p)) := by
  have hp : poly ∘ turn ∘ turn = poly := by funext p; simp
  simpa only [hp] using dz_turn poly p

private theorem poly_dx (x a b : ℝ) : dx poly (x,a,b) = a*b := by
  simp [dx, poly]

private theorem differentiable_lines (X A B : ℝ → ℝ) (t : ℝ)
    (hX : DifferentiableAt ℝ X t) (hA : DifferentiableAt ℝ A t)
    (hB : DifferentiableAt ℝ B t)
    (hzero : sqRadius (X t, A t, B t) = 0 → ∀ s, A s * B s = 0) :
    DifferentiableAt ℝ (fun s => f (X s, A s, B s)) t ∧
    DifferentiableAt ℝ (fun s => dx f (X s, A s, B s)) t := by
  by_cases h : sqRadius (X t, A t, B t) = 0
  · have hf : (fun s => f (X s, A s, B s)) = (fun _ => 0) := by
      funext s
      simp [f, poly, mul_assoc, hzero h s]
    have hfx : (fun s => dx f (X s, A s, B s)) = (fun _ => 0) := by
      funext s
      simp [fx_formula, hzero h s]
    rw [hf, hfx]
    exact ⟨differentiableAt_const _, differentiableAt_const _⟩
  · have hQ : DifferentiableAt ℝ (fun s => sqRadius (X s, A s, B s)) t :=
      ((hX.pow 2).add (hA.pow 2)).add (hB.pow 2)
    have h₁ := hQ.rpow_const (p := -(7 : ℝ)/2) (Or.inl h)
    have h₂ := hQ.rpow_const (p := -(9 : ℝ)/2) (Or.inl h)
    refine ⟨((hX.mul hA).mul hB).mul h₁, ?_⟩
    simp_rw [fx_formula]
    exact ((hA.mul hB).mul h₁).sub
      ((((differentiableAt_const _).mul (hX.pow 2)).mul (hA.mul hB)).mul h₂)

private theorem differentiable_f_fx (p : Point) :
    CoordinateDifferentiableAt f p ∧ CoordinateDifferentiableAt (dx f) p := by
  rcases p with ⟨x,a,b⟩
  have hx := differentiable_lines id (fun _ => a) (fun _ => b) x
    differentiableAt_id (differentiableAt_const _) (differentiableAt_const _)
    (fun h _ => by
      have ha : a = 0 := (coords_of_radius_zero h).2.1
      rw [ha, zero_mul])
  have ha := differentiable_lines (fun _ => x) id (fun _ => b) a
    (differentiableAt_const _) differentiableAt_id (differentiableAt_const _)
    (fun h _ => by
      have hb : b = 0 := (coords_of_radius_zero h).2.2
      rw [hb, mul_zero])
  have hb := differentiable_lines (fun _ => x) (fun _ => a) id b
    (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id
    (fun h _ => by
      have ha : a = 0 := (coords_of_radius_zero h).2.1
      rw [ha, zero_mul])
  exact ⟨⟨hx.1, ha.1, hb.1⟩, ⟨hx.2, ha.2, hb.2⟩⟩

private theorem coordinate_turn (u : Point → ℝ) (p : Point)
    (h : CoordinateDifferentiableAt u (turn p)) :
    CoordinateDifferentiableAt (u ∘ turn) p :=
  ⟨h.2.2, h.1, h.2.1⟩

private theorem f_discontinuous : ¬ ContinuousAt f (0, 0, 0) := by
  intro h
  have hd : Continuous (fun t : ℝ => ((t,t,t) : Point)) := by fun_prop
  have hc : ContinuousAt (fun t : ℝ => f (t,t,t)) 0 :=
    ContinuousAt.comp (g := f) (f := fun t : ℝ => ((t,t,t) : Point)) h hd.continuousAt
  let c : ℝ := (3 : ℝ)^(-(7 : ℝ)/2)
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc c hcpos
  let t := min 1 (δ/2)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htδ : t < δ := (min_le_right _ _).trans_lt (by linarith)
  have hval : f (t,t,t) = c / t^4 := by
    have hq : sqRadius (t,t,t) = 3*t^2 := by unfold sqRadius; dsimp; ring
    have hp : (t^2)^(-(7 : ℝ)/2) = (t^7)⁻¹ := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      norm_num
    unfold f poly
    rw [hq, Real.mul_rpow (by norm_num) (sq_nonneg t), hp]
    change t*t*t*(c*(t^7)⁻¹) = c / t^4
    field_simp [ht.ne']
  have hdist : dist t (0 : ℝ) < δ := by
    simpa [Real.dist_eq, abs_of_pos ht] using htδ
  specialize hclose hdist
  change dist (f (t,t,t)) (f (0,0,0)) < c at hclose
  have hf0 : f (0,0,0) = 0 := by simp [f, poly]
  rw [hf0, hval, Real.dist_eq, sub_zero,
    abs_of_pos (div_pos hcpos (pow_pos ht 4))] at hclose
  have ht4 : t^4 ≤ 1 := by
    simpa using (pow_le_pow_left₀ ht.le ht₁ 4)
  have hh := (div_lt_iff₀ (pow_pos ht 4)).mp hclose
  nlinarith [mul_le_mul_of_nonneg_left ht4 hcpos.le]

private def positiveCube (t : ℝ) : Set Point :=
  Icc t (2*t) ×ˢ (Icc t (2*t) ×ˢ Icc t (2*t))

private theorem cube_volume (t : ℝ) :
    volume (positiveCube t) = ENNReal.ofReal t * (ENNReal.ofReal t * ENNReal.ofReal t) := by
  unfold positiveCube
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp [Real.volume_Icc, show 2*t - t = t by ring]

private theorem cube_bound (c t : ℝ) (hc : c = (12 : ℝ)^(-(7 : ℝ)/2)) (ht : 0 < t)
    {p : Point} (hp : p ∈ positiveCube t) : c / t^4 ≤ ‖f p‖ := by
  rcases p with ⟨x,y,z⟩
  rcases hp with ⟨⟨hxt,hx2⟩, ⟨hyt,hy2⟩, ⟨hzt,hz2⟩⟩
  have hx : 0 < x := ht.trans_le hxt
  have hy : 0 < y := ht.trans_le hyt
  have hz : 0 < z := ht.trans_le hzt
  have hq : 0 < sqRadius (x,y,z) := by
    unfold sqRadius
    dsimp
    positivity
  have hqle : sqRadius (x,y,z) ≤ 12*t^2 := by
    have hx' := pow_le_pow_left₀ hx.le hx2 2
    have hy' := pow_le_pow_left₀ hy.le hy2 2
    have hz' := pow_le_pow_left₀ hz.le hz2 2
    unfold sqRadius
    dsimp
    nlinarith
  have hpoly : t^3 ≤ poly (x,y,z) := by
    rw [show t^3 = t*t*t by ring]
    exact mul_le_mul (mul_le_mul hxt hyt ht.le hx.le) hzt ht.le (mul_nonneg hx.le hy.le)
  have hp : (t^2)^(-(7 : ℝ)/2) = (t^7)⁻¹ := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  have hrpow := Real.rpow_le_rpow_of_nonpos hq hqle (show -(7 : ℝ)/2 ≤ 0 by norm_num)
  calc
    c / t^4 = t^3 * (12*t^2)^(-(7 : ℝ)/2) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (12 : ℝ)) (sq_nonneg t), ← hc, hp]
      field_simp [ht.ne']
    _ ≤ f (x,y,z) := by
      exact mul_le_mul hpoly hrpow (Real.rpow_nonneg (by positivity) _) ((pow_pos ht 3).le.trans hpoly)
    _ ≤ ‖f (x,y,z)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _

private theorem cube_subset_ball {t r : ℝ} (ht : 0 < t) (htr : 2*t < r) :
    positiveCube t ⊆ Metric.ball (0 : Point) r := by
  rintro ⟨x,y,z⟩ ⟨⟨hxt,hx2⟩, ⟨hyt,hy2⟩, ⟨hzt,hz2⟩⟩
  change dist ((x,y,z) : Point) (0,0,0) < r
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff,
    abs_of_nonneg (ht.le.trans hxt), abs_of_nonneg (ht.le.trans hyt),
    abs_of_nonneg (ht.le.trans hzt)]
  exact ⟨hx2.trans_lt htr, hy2.trans_lt htr, hz2.trans_lt htr⟩

/-- A cube of side length `t` contributes at least a positive constant divided by `t`. -/
private theorem f_not_integrable (r : ℝ) (hr : 0 < r) :
    ¬ IntegrableOn f (Metric.ball (0 : Point) r) := by
  intro hf
  let U := Metric.ball (0 : Point) r
  let L := ∫⁻ p in U, ENNReal.ofReal ‖f p‖
  have hL : L < ⊤ := (hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral
  let c : ℝ := (12 : ℝ)^(-(7 : ℝ)/2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hM : 0 < L.toReal + 1 := by positivity
  obtain ⟨t, ht, htmin⟩ := exists_between (lt_min (show 0 < r/2 by positivity) (div_pos hc hM))
  have htr : 2*t < r := by linarith [htmin.trans_le (min_le_left _ _)]
  have htM : L.toReal + 1 < c/t := by
    apply (lt_div_iff₀ ht).2
    rw [mul_comm]
    exact (lt_div_iff₀ hM).1 (htmin.trans_le (min_le_right _ _))
  have hcube : MeasurableSet (positiveCube t) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hbound : ENNReal.ofReal (c/t) ≤ L := calc
    ENNReal.ofReal (c/t) = ∫⁻ _ in positiveCube t, ENNReal.ofReal (c / t^4) := by
      rw [setLIntegral_const, cube_volume, ← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_mul (div_nonneg hc.le (pow_nonneg ht.le 4))]
      congr 1
      field_simp [ht.ne']
    _ ≤ ∫⁻ p in positiveCube t, ENNReal.ofReal ‖f p‖ :=
      setLIntegral_mono' hcube fun p hp => ENNReal.ofReal_le_ofReal (cube_bound c t rfl ht hp)
    _ ≤ L := lintegral_mono_set (cube_subset_ball ht htr)
  have hreal := ENNReal.toReal_mono hL.ne hbound
  rw [ENNReal.toReal_ofReal (div_nonneg hc.le ht.le)] at hreal
  linarith

private theorem mul_not_integrable_of_locally_constant {U : Set Point} {g : Point → ℝ}
    {r c : ℝ} (hr : 0 < r) (hc : c ≠ 0) (hsub : Metric.ball (0 : Point) r ⊆ U)
    (hg : EqOn g (fun _ => c) (Metric.ball (0 : Point) r)) :
    ¬ IntegrableOn (fun p => f p * g p) U := by
  intro h
  let V := Metric.ball (0 : Point) r
  have heq : EqOn (fun p => f p * g p) (fun p => c * f p) V := by
    intro p hp
    change f p * g p = c * f p
    rw [hg hp, mul_comm]
  have hprod : IntegrableOn (fun p => c * f p) V :=
    (h.mono_set hsub).congr_fun heq Metric.isOpen_ball.measurableSet
  apply f_not_integrable r hr
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) f).mp hprod

private theorem coordinate_congr {u v : Point → ℝ} {p : Point} (h : u =ᶠ[𝓝 p] v) :
    dx u p = dx v p ∧ dy u p = dy v p ∧ dz u p = dz v p := by
  have hx : Continuous (fun t : ℝ => ((t,p.2.1,p.2.2) : Point)) := by fun_prop
  have hy : Continuous (fun t : ℝ => ((p.1,t,p.2.2) : Point)) := by fun_prop
  have hz : Continuous (fun t : ℝ => ((p.1,p.2.1,t) : Point)) := by fun_prop
  exact ⟨(h.comp_tendsto hx.continuousAt).deriv_eq,
    (h.comp_tendsto hy.continuousAt).deriv_eq, (h.comp_tendsto hz.continuousAt).deriv_eq⟩

private theorem laplacian_congr_on {u v : Point → ℝ} {U : Set Point}
    (hU : IsOpen U) (h : EqOn u v U) :
    EqOn (pointwiseLaplacian u) (pointwiseLaplacian v) U := by
  intro p hp
  have hfirst : ∀ᶠ q in 𝓝 p, dx u q = dx v q ∧ dy u q = dy v q ∧ dz u q = dz v q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hnear : ∀ᶠ y in 𝓝 q, y ∈ U := hU.mem_nhds hq
    exact coordinate_congr (hnear.mono fun _ hy => h hy)
  unfold pointwiseLaplacian
  rw [(coordinate_congr (hfirst.mono fun _ H => H.1)).1,
    (coordinate_congr (hfirst.mono fun _ H => H.2.1)).2.1,
    (coordinate_congr (hfirst.mono fun _ H => H.2.2)).2.2]

private theorem laplacian_square (p : Point) :
    pointwiseLaplacian (fun q => q.1^2) p = 2 := by
  simp [pointwiseLaplacian, dx, dy, dz]

private theorem test_pairings_fail (r : ℝ) (hr : 0 < r) :
    let U := Metric.ball (0 : Point) r
    ¬ IntegrableOn f U ∧
    (∃ φ, TestFunctionIn U φ ∧ ¬ IntegrableOn (fun p => f p * φ p) U) ∧
    (∃ ψ, TestFunctionIn U ψ ∧
      ¬ IntegrableOn (fun p => f p * pointwiseLaplacian ψ p) U) := by
  let U := Metric.ball (0 : Point) r
  let V := Metric.ball (0 : Point) (r/4)
  let bump : ContDiffBump (0 : Point) := ⟨r/4, r/2, by linarith, by linarith⟩
  have hVU : V ⊆ U := Metric.ball_subset_ball (by linarith)
  have hsupp : tsupport (bump : Point → ℝ) ⊆ U := by
    rw [bump.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change r/2 < r; linarith)
  have hone : EqOn (bump : Point → ℝ) (fun _ => 1) V :=
    fun _ hp => bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
  let ψ : Point → ℝ := fun p => p.1^2 * bump p
  have hψ : EqOn ψ (fun p => p.1^2) V := fun p hp => by simp [ψ, hone hp]
  have hsmooth : ContDiff ℝ ∞ ψ := (contDiff_fst.pow 2).mul bump.contDiff
  refine ⟨f_not_integrable r hr, ⟨bump, ⟨bump.contDiff, bump.hasCompactSupport, hsupp⟩,
    mul_not_integrable_of_locally_constant (by linarith : 0 < r/4) one_ne_zero hVU hone⟩,
    ⟨ψ, ⟨hsmooth, bump.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans hsupp⟩, ?_⟩⟩
  apply mul_not_integrable_of_locally_constant (by linarith : 0 < r/4)
    (show (2 : ℝ) ≠ 0 by norm_num) hVU
  intro p hp
  exact (laplacian_congr_on Metric.isOpen_ball hψ hp).trans (laplacian_square p)

private theorem current_factor {q : ℝ} (hq : 0 < q) :
    q^(-(9 : ℝ)/2) = q * q^(-(11 : ℝ)/2) := by
  convert Real.rpow_add hq (1 : ℝ) (-(11 : ℝ)/2) using 1 <;> norm_num

private theorem laplace_f (p : Point) :
    dx (dx f) p + dy (dy f) p + dz (dz f) p = 0 := by
  rw [dy_f, dy_turn, dz_f, dz_turn]
  rcases p with ⟨x,a,b⟩
  change dx (dx f) (x,a,b) + dx (dx f) (a,b,x) + dx (dx f) (b,x,a) = 0
  rw [fxx_formula, fxx_formula, fxx_formula]
  have h₁ : sqRadius (a,b,x) = sqRadius (x,a,b) := radius_turn (x,a,b)
  have h₂ : sqRadius (b,x,a) = sqRadius (x,a,b) :=
    (radius_turn (turn (x,a,b))).trans h₁
  rw [h₁, h₂]
  rcases (radius_nonneg (x,a,b)).lt_or_eq with h | h
  · rw [current_factor h]
    unfold sqRadius
    dsimp
    ring
  · obtain ⟨hx,ha,hb⟩ := coords_of_radius_zero h.symm
    change x = 0 at hx
    change a = 0 at ha
    change b = 0 at hb
    simp [hx,ha,hb]

private theorem green_x (p : Point) :
    -7 * currentX p = poly p * dx f p - f p * dx poly p := by
  rcases p with ⟨x,a,b⟩
  rw [fx_formula, poly_dx]
  unfold f currentX poly
  dsimp
  ring

private theorem green (p : Point) :
    -7 * currentX p = poly p * dx f p - f p * dx poly p ∧
    -7 * currentY p = poly p * dy f p - f p * dy poly p ∧
    -7 * currentZ p = poly p * dz f p - f p * dz poly p := by
  refine ⟨green_x p, ?_, ?_⟩
  · simpa only [poly_turn, f, radius_turn, dy_f, Function.comp_apply, currentY, dy_poly] using
      green_x (turn p)
  · simpa only [poly_turn, f, radius_turn, dz_f, Function.comp_apply, currentZ, dz_poly] using
      green_x (turn (turn p))

private theorem divergence (p : Point) :
    dx currentX p + dy currentY p + dz currentZ p = 0 := by
  change dx currentX p + dx currentX (turn p) + dx currentX (turn (turn p)) = 0
  rcases p with ⟨x,a,b⟩
  change dx currentX (x,a,b) + dx currentX (a,b,x) + dx currentX (b,x,a) = 0
  rw [current_dx, current_dx, current_dx]
  have h₁ : sqRadius (a,b,x) = sqRadius (x,a,b) := radius_turn (x,a,b)
  have h₂ : sqRadius (b,x,a) = sqRadius (x,a,b) :=
    (radius_turn (turn (x,a,b))).trans h₁
  rw [h₁, h₂]
  rcases (radius_nonneg (x,a,b)).lt_or_eq with h | h
  · rw [current_factor h]
    unfold sqRadius
    dsimp
    ring
  · obtain ⟨hx,ha,hb⟩ := coords_of_radius_zero h.symm
    change x = 0 at hx
    change a = 0 at ha
    change b = 0 at hb
    simp [hx,ha,hb]

private theorem continuous_current_dx (a b : ℝ) :
    Continuous (fun t => dx currentX (t,a,b)) := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨ha,hb⟩ := h
    simp [ha, hb, current_dx, continuous_const]
  · have hne (t : ℝ) : sqRadius (t,a,b) ≠ 0 := by
      intro hz
      exact h ⟨(coords_of_radius_zero hz).2.1, (coords_of_radius_zero hz).2.2⟩
    have hq : Continuous (fun t => sqRadius (t,a,b)) := by
      unfold sqRadius
      fun_prop
    have h₁ := hq.rpow_const (p := -(9 : ℝ)/2) (fun x => Or.inl (hne x))
    have h₂ := hq.rpow_const (p := -(11 : ℝ)/2) (fun x => Or.inl (hne x))
    simp_rw [current_dx]
    fun_prop

private theorem flux_fiber (a b : ℝ) :
    (∫ t in (-1 : ℝ)..1, dx currentX (t, a, b)) = flux a b := by
  unfold flux
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => currentX (t,a,b)) _ ((continuous_current_dx a b).intervalIntegrable _ _)
  intro t _
  rw [current_dx]
  exact current_formula t a b

private theorem fiber_smooth (a b : ℝ) :
    ContDiff ℝ 1 (fun t => currentX (t,a,b)) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (current_formula t a b).differentiableAt, continuous_current_dx a b⟩

private theorem flux_formula (a b : ℝ) :
    flux a b = 2*(a*b)^2*(1+a^2+b^2)^(-(9 : ℝ)/2) := by
  unfold flux currentX poly sqRadius
  dsimp
  norm_num
  ring

private theorem flux_continuous :
    Continuous (Function.uncurry (fun b a => flux a b)) := by
  change Continuous (fun p : ℝ × ℝ => flux p.2 p.1)
  simp_rw [flux_formula]
  have hq : Continuous (fun p : ℝ × ℝ => 1+p.2^2+p.1^2) := by fun_prop
  have hp := hq.rpow_const (p := -(9 : ℝ)/2)
    (fun p => Or.inl (ne_of_gt (by positivity)))
  fun_prop

private theorem flux_nonneg (a b : ℝ) : 0 ≤ flux a b := by
  rw [flux_formula]
  positivity

private theorem flux_pos (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < flux a b := by
  rw [flux_formula]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero ha hb)))
    (Real.rpow_pos_of_pos (by positivity) _)

private theorem outer_continuous :
    Continuous (fun b => ∫ a in (-1 : ℝ)..1, flux a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    flux_continuous continuous_const

private theorem flux_double_pos :
    0 < ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, flux a b := by
  apply intervalIntegral.integral_pos (by norm_num) outer_continuous.continuousOn
  · intro b _
    exact intervalIntegral.integral_nonneg (by norm_num) (fun a _ => flux_nonneg a b)
  · refine ⟨1, by simp, ?_⟩
    have hc : Continuous (fun a => flux a 1) :=
      flux_continuous.comp (continuous_const.prodMk continuous_id)
    apply intervalIntegral.integral_pos (by norm_num) hc.continuousOn
    · exact fun a _ => flux_nonneg a 1
    · exact ⟨1, by simp, flux_pos 1 1 one_ne_zero one_ne_zero⟩

private theorem iterableX : Iterable (fun t a b => dx currentX (t,a,b)) := by
  refine ⟨fun a b => (continuous_current_dx a b).intervalIntegrable _ _, ?_, ?_⟩
  · intro b
    simp_rw [flux_fiber]
    have hc : Continuous (fun a => flux a b) :=
      flux_continuous.comp (continuous_const.prodMk continuous_id)
    exact hc.intervalIntegrable _ _
  · simp_rw [flux_fiber]
    exact outer_continuous.intervalIntegrable _ _

private theorem no_cyclic_fubini (D : Submodule ℝ (Point → ℝ)) (J : D →ₗ[ℝ] ℝ)
    (hx : dx currentX ∈ D) (hy : dy currentY ∈ D) (hz : dz currentZ ∈ D) :
    ¬ CyclicFubini D J := by
  rintro ⟨hX, hY, hZ⟩
  let X : D := ⟨dx currentX, hx⟩
  let Y : D := ⟨dy currentY, hy⟩
  let Z : D := ⟨dz currentZ, hz⟩
  have hsum : X + Y + Z = 0 := by
    apply Subtype.ext
    funext p
    exact divergence p
  have hz' := congrArg J hsum
  rw [map_add, map_add, map_zero, hX X iterableX, hY Y iterableX, hZ Z iterableX] at hz'
  change iteratedX (dx currentX) + iteratedY (dy currentY) + iteratedZ (dz currentZ) = 0 at hz'
  change (∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
            dx currentX (t,a,b)) +
      (∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
            dx currentX (t,a,b)) +
      (∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
            dx currentX (t,a,b)) = 0 at hz'
  simp_rw [flux_fiber] at hz'
  linarith [flux_double_pos]

end OMA.FubiniObstruction

open OMA.FubiniObstruction in
theorem OMA.solution : type_of% @OMA.S_mo_509162.main := by
  refine ⟨?_, f_discontinuous, test_pairings_fail, green, divergence, ?_, no_cyclic_fubini⟩
  · intro p
    obtain ⟨hf, hfx⟩ := differentiable_f_fx p
    refine ⟨hf, hfx, ?_, ?_, laplace_f p⟩
    · rw [dy_f]
      exact coordinate_turn _ p (differentiable_f_fx (turn p)).2
    · rw [dz_f]
      exact coordinate_turn _ p (coordinate_turn _ (turn p)
        (differentiable_f_fx (turn (turn p))).2)
  · intro a b
    exact ⟨fiber_smooth a b, flux_fiber a b, flux_fiber a b, flux_fiber a b⟩
