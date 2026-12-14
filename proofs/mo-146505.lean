import OMAStatements.S_mo_146505

/-
The cosine addition formula gives a constant term, an even cosine term, and an odd sine term.
A small Gaussian perturbation makes the quadratic form strictly positive. A determinant on
the even subspace gives two eigenvalues above 1, and the quadratic form on functions with
both even moments zero bounds the dimension of the eigenspaces above 1 by two.
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace OMA.P146505

open OMA.S_mo_146505

noncomputable section

private abbrev J := Icc (-1 : ℝ) 1
private abbrev V := C(J, ℝ)
private abbrev A := V →L[ℝ] V

private instance : Nonempty J := ⟨⟨0, by norm_num⟩⟩

private def vol : Measure J := (volume : Measure ℝ).comap Subtype.val

private lemma vol_univ : vol univ = 2 := by
  rw [vol, comap_subtype_coe_apply (s := J) measurableSet_Icc (volume : Measure ℝ) univ]
  rw [Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

private instance : IsFiniteMeasure vol := ⟨by rw [vol_univ]; norm_num⟩

private lemma vol_real : vol.real univ = 2 := by
  norm_num [Measure.real, vol_univ]

private lemma cint {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {m : Measure X} [IsFiniteMeasure m] {f : X → E} (h : Continuous f) :
    Integrable f m :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma int_restrict (f : ℝ → ℝ) :
    (∫ x : J, f x ∂vol) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [vol, integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private def clamp : ℝ → J := projIcc (-1) 1 (by norm_num)

private lemma clamp_mem (x : ℝ) (hx : x ∈ J) : clamp x = ⟨x, hx⟩ :=
  projIcc_of_mem _ hx

private def extend (f : V) (x : ℝ) : ℝ := f (clamp x)

private lemma extend_cont (f : V) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

private def restrict (f : ℝ → ℝ) (hf : Continuous f) : V :=
  ⟨fun x => f x, hf.comp continuous_subtype_val⟩

private lemma abs_le_one (x : J) : |(x : ℝ)| ≤ 1 :=
  abs_le.mpr x.2

private def pairing (f : V) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, f x * g x ∂vol
      map_add' := fun g h => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (cint (f.continuous.mul g.continuous))
          (cint (f.continuous.mul h.continuous))
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (f _) c]
        exact integral_const_mul c _ }
    (2 * ‖f‖) (fun g => by
      calc
        ‖∫ x, f x * g x ∂vol‖ ≤ (‖f‖ * ‖g‖) * vol.real univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by
            rw [norm_mul]
            exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x)
              (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [vol_real]; ring)

@[simp] private lemma pairing_apply (f g : V) :
    pairing f g = ∫ x, f x * g x ∂vol := rfl

private lemma pairing_comm (f g : V) : pairing f g = pairing g f := by
  simp only [pairing_apply, mul_comm]

private lemma pairing_self_pos {f : V} (hf : f ≠ 0) : 0 < pairing f f := by
  simp only [pairing_apply]
  have he : (fun x : J => f x * f x) = fun x : J => extend f x * extend f x := by
    funext x
    simp [extend, clamp_mem _ x.2]
  rw [he, int_restrict (fun x => extend f x * extend f x)]
  apply intervalIntegral.integral_pos (by norm_num) ((extend_cont f).mul (extend_cont f)).continuousOn
  · intro x _
    exact mul_self_nonneg _
  · obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (ContinuousMap.ext h)
    exact ⟨x, x.2, by simpa [extend, clamp_mem _ x.2] using mul_self_pos.mpr hx⟩

private def sectionOf (K : ℝ → ℝ) (hK : Continuous K) : C(J, V) :=
  (⟨fun p : J × J => K ((p.2 : ℝ) - p.1), by fun_prop⟩ : C(J × J, ℝ)).curry

private def op (K : ℝ → ℝ) (hK : Continuous K) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y : J, ‖K ((x : ℝ) - y)‖ ≤ B) : A :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y • sectionOf K hK y ∂vol
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_smul]
        exact integral_add (cint (f.continuous.smul (sectionOf K hK).continuous))
          (cint (g.continuous.smul (sectionOf K hK).continuous))
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        exact integral_smul c _ }
    (2 * B) (fun f => by
      calc
        ‖∫ y, f y • sectionOf K hK y ∂vol‖ ≤ (‖f‖ * B) * vol.real univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => by
            rw [norm_smul]
            exact mul_le_mul (f.norm_coe_le_norm y)
              ((ContinuousMap.norm_le _ hB).2 fun x => hbound x y) (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [vol_real]; ring)

private lemma op_apply (K : ℝ → ℝ) (hK : Continuous K) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y : J, ‖K ((x : ℝ) - y)‖ ≤ B) (f : V) (x : J) :
    op K hK B hB hbound f x = ∫ y : J, K ((x : ℝ) - y) * f y ∂vol := by
  change (ContinuousMap.evalCLM ℝ x) (∫ y, f y • sectionOf K hK y ∂vol) = _
  have hi : Integrable (fun y => f y • sectionOf K hK y) vol :=
    cint (f.continuous.smul (sectionOf K hK).continuous)
  refine ((ContinuousMap.evalCLM ℝ x).integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_comm _ _

private def gauss (t : ℝ) : ℝ := Real.exp (-t ^ 2)
private lemma gauss_cont : Continuous gauss := by unfold gauss; fun_prop
private lemma gauss_bound (t : ℝ) : ‖gauss t‖ ≤ 1 := by
  unfold gauss
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))

private def G : A := op gauss gauss_cont 1 zero_le_one fun x y => gauss_bound (x - y)

private lemma G_apply (f : V) (x : J) :
    G f x = ∫ y : J, gauss ((x : ℝ) - y) * f y ∂vol :=
  op_apply _ _ _ _ _ _ _

private lemma G_norm : ‖G‖ ≤ 2 := by
  unfold G op
  exact (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans (by norm_num)

private lemma pair_add_left (f g h : V) :
    pairing (f + g) h = pairing f h + pairing g h := by
  rw [pairing_comm (f + g), map_add, pairing_comm h f, pairing_comm h g]

private lemma pair_sub_left (f g h : V) :
    pairing (f - g) h = pairing f h - pairing g h := by
  rw [pairing_comm (f - g), map_sub, pairing_comm h f, pairing_comm h g]

private lemma pair_smul_left (r : ℝ) (f g : V) :
    pairing (r • f) g = r * pairing f g := by
  rw [pairing_comm (r • f), map_smul, pairing_comm g f, smul_eq_mul]

private lemma pair_self_nonneg (f : V) : 0 ≤ pairing f f :=
  integral_nonneg fun x => mul_self_nonneg (f x)

private lemma pair_cauchy (f g : V) : (pairing f g)^2 ≤ pairing f f * pairing g g := by
  by_cases hg : g = 0
  · simp [hg]
  have hp := pairing_self_pos hg
  have hh := pair_self_nonneg (f - (pairing f g / pairing g g) • g)
  rw [pair_sub_left] at hh
  simp only [map_sub, map_smul, pair_smul_left, smul_eq_mul] at hh
  rw [pairing_comm g f] at hh
  have he : pairing f f - pairing f g / pairing g g * pairing f g -
      (pairing f g / pairing g g * pairing f g - pairing f g / pairing g g *
        (pairing f g / pairing g g * pairing g g)) =
      (pairing f f * pairing g g - (pairing f g)^2) / pairing g g := by
    field_simp [hp.ne']
    ring
  rw [he] at hh
  apply sub_nonneg.mp
  by_contra! h
  exact (not_lt_of_ge hh) (div_neg_of_neg_of_pos h hp)

private lemma G_symm (f g : V) : pairing f (G g) = pairing g (G f) := by
  simp only [pairing_apply, G_apply, ← integral_const_mul]
  have hi : Integrable (fun p : J × J => f p.1 * (gauss ((p.1 : ℝ) - p.2) * g p.2))
      (vol.prod vol) := cint (by unfold gauss; fun_prop)
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : gauss ((x : ℝ) - y) = gauss ((y : ℝ) - x) := by
    unfold gauss
    congr 1
    ring
  dsimp only
  rw [he]
  ring

private lemma G_form_le (f : V) : pairing f (G f) ≤ 2 * pairing f f := by
  let af : V := ⟨fun x => ‖f x‖, f.continuous.norm⟩
  let m := ∫ x, ‖f x‖ ∂vol
  have hpoint (x : J) : ‖G f x‖ ≤ m := by
    rw [G_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono (cint (f := fun y : J => ‖gauss ((x : ℝ) - y) * f y‖)
      ((gauss_cont.comp (by fun_prop)).mul f.continuous).norm) (cint f.continuous.norm)
    intro y
    change ‖gauss ((x : ℝ) - y) * f y‖ ≤ ‖f y‖
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (gauss_bound ((x : ℝ) - y)) (norm_nonneg (f y))
  have hone : pairing (1 : V) 1 = 2 := by simp [integral_const, vol_real]
  have ha : pairing (1 : V) af = m := by simp [af, m]
  have haf : pairing af af = pairing f f := by
    simp [pairing_apply, af, Real.norm_eq_abs, abs_mul_abs_self]
  calc
    pairing f (G f) ≤ ∫ x, m * ‖f x‖ ∂vol := by
      rw [pairing_apply]
      apply integral_mono (cint (f.continuous.mul (G f).continuous))
        (cint (continuous_const.mul f.continuous.norm))
      intro x
      change f x * G f x ≤ m * ‖f x‖
      calc
        f x * G f x ≤ ‖f x * G f x‖ := le_abs_self _
        _ = ‖G f x‖ * ‖f x‖ := by rw [norm_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hpoint x) (norm_nonneg _)
    _ = m ^ 2 := by rw [integral_const_mul]; ring
    _ ≤ _ := by simpa only [hone, ha, haf] using pair_cauchy (1 : V) af

private def w : ℝ := 5 * Real.pi / 4
private lemma w_gt : 8 / 3 < w := by
  unfold w
  linarith [Real.pi_gt_three]

private lemma w_pos : 0 < w := by linarith [w_gt]

private def c : V := restrict (fun x => Real.cos (w * x)) (by fun_prop)
private def s : V := restrict (fun x => Real.sin (w * x)) (by fun_prop)

private lemma p11 : pairing (1 : V) 1 = 2 := by simp [integral_const, vol_real]

private lemma int_cos_mul {k : ℝ} (hk : k ≠ 0) :
    (∫ x in (-1 : ℝ)..1, Real.cos (k * x)) = 2 * Real.sin k / k := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hk, integral_cos]
  simp [Real.sin_neg]
  ring

private lemma sin_twice_w : Real.sin (2 * w) = 1 := by
  rw [show 2 * w = Real.pi / 2 + (2 * Real.pi) by unfold w; ring,
    Real.sin_add_two_pi, Real.sin_pi_div_two]

private lemma sin_w_sq : Real.sin w ^ 2 = 1 / 2 := by
  rw [show w = Real.pi / 4 + Real.pi by unfold w; ring, Real.sin_add_pi,
    Real.sin_pi_div_four, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma pc1 : pairing c 1 = 2 * Real.sin w / w := by
  simp only [pairing_apply, ContinuousMap.one_apply, mul_one]
  change (∫ x : J, Real.cos (w * x) ∂vol) = _
  rw [int_restrict (fun x => Real.cos (w * x)), int_cos_mul w_pos.ne']

private lemma pcc : pairing c c = 1 + 1 / (2 * w) := by
  simp only [pairing_apply]
  change (∫ x : J, Real.cos (w * x) * Real.cos (w * x) ∂vol) = _
  rw [int_restrict (fun x => Real.cos (w * x) * Real.cos (w * x))]
  have he (x : ℝ) : Real.cos (w * x) * Real.cos (w * x) =
      (1 + Real.cos (2 * w * x)) / 2 := by
    rw [show 2 * w * x = 2 * (w * x) by ring, Real.cos_two_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous
      (fun x : ℝ => Real.cos (2 * w * x))).intervalIntegrable _ _),
    int_cos_mul (mul_ne_zero two_ne_zero w_pos.ne'), sin_twice_w]
  norm_num [intervalIntegral.integral_const]
  ring

private lemma pss : pairing s s = 1 - 1 / (2 * w) := by
  have h : pairing s s + pairing c c = 2 := by
    simp only [pairing_apply]
    have hs : Integrable (fun x => s x * s x) vol := cint (s.continuous.mul s.continuous)
    have hc : Integrable (fun x => c x * c x) vol := cint (c.continuous.mul c.continuous)
    rw [← integral_add hs hc]
    convert (integral_const (μ := vol) (1 : ℝ)) using 1
    · congr 1
      funext x
      change Real.sin (w * x) * Real.sin (w * x) +
        Real.cos (w * x) * Real.cos (w * x) = 1
      simpa only [pow_two] using Real.sin_sq_add_cos_sq (w * x)
    · simp [vol_real]
  rw [pcc] at h
  linarith

private def weight : V := restrict gauss gauss_cont

private def coeff (n : ℕ) : ℝ := 2 ^ n / n.factorial

private lemma coeff_pos (n : ℕ) : 0 < coeff n := by
  unfold coeff
  positivity

private lemma coeff_summable : Summable coeff := Real.summable_pow_div_factorial 2

private def mon (n : ℕ) : V := restrict (fun x => x ^ n) (by fun_prop)

private lemma gauss_expand (x y : J) :
    gauss ((x : ℝ) - y) = ∑' n : ℕ, coeff n * (weight x * mon n x) * (weight y * mon n y) := by
  change Real.exp (-((x : ℝ) - y) ^ 2) =
    ∑' n : ℕ, coeff n * (gauss x * (x : ℝ) ^ n) * (gauss y * (y : ℝ) ^ n)
  rw [show -((x : ℝ) - y)^2 = (-(x : ℝ)^2 + -(y : ℝ)^2) + (2 * x * y) by ring,
    Real.exp_add, Real.exp_add (-(x : ℝ)^2)]
  change gauss x * gauss y * Real.exp (2 * x * y) = _
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  congr 1
  funext n
  unfold coeff
  rw [mul_pow, mul_pow]
  ring

private lemma poly_monomial_dense {f : V} (hf : ∀ n : ℕ, pairing f (mon n) = 0) : f = 0 := by
  have hp (p : Polynomial ℝ) : pairing f (p.toContinuousMapOn J) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he : (p + q).toContinuousMapOn J = p.toContinuousMapOn J + q.toContinuousMapOn J := by
        ext x
        simp
      rw [he, map_add, hp, hq, add_zero]
    | monomial n a =>
      have he : (Polynomial.monomial n a).toContinuousMapOn J = a • mon n := by
        ext x
        simp [mon, restrict, Polynomial.eval_monomial]
      rw [he, map_smul, hf, smul_zero]
  have hc : IsClosed {g : V | pairing f g = 0} :=
    isClosed_eq (pairing f).continuous continuous_const
  have hsub : (polynomialFunctions J : Set V) ⊆ {g | pairing f g = 0} := by
    rw [polynomialFunctions_coe]
    rintro g ⟨p, rfl⟩
    exact hp p
  have hh : pairing f f = 0 :=
    (closure_minimal hsub hc) (continuousMap_mem_polynomialFunctions_closure _ _ f)
  by_contra hn
  exact (pairing_self_pos hn).ne' hh

private lemma gauss_form_pos {f : V} (hf : f ≠ 0) : 0 < pairing f (G f) := by
  let g : V := weight * f
  let F (n : ℕ) (p : J × J) := coeff n * (g p.1 * mon n p.1) * (g p.2 * mon n p.2)
  have hc (n : ℕ) : Continuous (F n) := by
    unfold F
    fun_prop
  have hb (n : ℕ) (p : J × J) : ‖F n p‖ ≤ coeff n * (‖g‖ * ‖g‖) := by
    have hm (x : J) : ‖mon n x‖ ≤ 1 := by
      change ‖(x : ℝ) ^ n‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (abs_le_one x)
    have hh (x : J) : ‖g x * mon n x‖ ≤ ‖g‖ := by
      rw [norm_mul]
      exact (mul_le_mul (g.norm_coe_le_norm x) (hm x) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_one _)
    unfold F
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (coeff_pos n).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hh _) (hh _) (norm_nonneg _) (norm_nonneg _))
      (coeff_pos n).le
  have hs : Summable (fun n => ∫ p, ‖F n p‖ ∂vol.prod vol) := by
    apply ((coeff_summable.mul_right (‖g‖ * ‖g‖)).mul_right ((vol.prod vol).real univ)).of_nonneg_of_le
    · exact fun n => integral_nonneg fun p => norm_nonneg _
    · intro n
      refine (le_abs_self _).trans ?_
      exact norm_integral_le_of_norm_le_const (μ := vol.prod vol)
        (f := fun p => ‖F n p‖) (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hb n p)
  have hs_int := hasSum_integral_of_summable_integral_norm (fun n => cint (hc n)) hs
  have hpoint (p : J × J) : (∑' n, F n p) = f p.1 * (gauss ((p.1 : ℝ) - p.2) * f p.2) := by
    rw [gauss_expand, ← tsum_mul_right, ← tsum_mul_left]
    congr 1
    funext n
    change _ = f p.1 * (coeff n * (weight p.1 * mon n p.1) *
      (weight p.2 * mon n p.2) * f p.2)
    simp only [F, g, ContinuousMap.mul_apply]
    ring
  have hprod : Integrable (fun p : J × J => f p.1 * (gauss ((p.1 : ℝ) - p.2) * f p.2))
      (vol.prod vol) := cint (by unfold gauss; fun_prop)
  have he : (∫ p, (∑' n, F n p) ∂vol.prod vol) = pairing f (G f) := by
    simp_rw [hpoint]
    rw [integral_prod _ hprod]
    simp only [pairing_apply, G_apply, integral_const_mul]
  have hi (n : ℕ) : (∫ p, F n p ∂vol.prod vol) = coeff n * (pairing g (mon n))^2 := by
    have hF : F n = fun p => coeff n * ((g p.1 * mon n p.1) * (g p.2 * mon n p.2)) := by
      funext p
      unfold F
      ring
    rw [hF]
    rw [integral_const_mul, integral_prod_mul (f := fun x => g x * mon n x)
      (g := fun x => g x * mon n x), pairing_apply, pow_two]
  simp_rw [hi, he] at hs_int
  have hg : g ≠ 0 := by
    intro hg
    apply hf
    ext x
    have hx := ContinuousMap.congr_fun hg x
    change gauss x * f x = 0 at hx
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
  obtain ⟨n, hn⟩ : ∃ n, pairing g (mon n) ≠ 0 := by
    by_contra! h
    exact hg (poly_monomial_dense h)
  rw [← hs_int.tsum_eq]
  exact (mul_pos (coeff_pos n) (sq_pos_of_ne_zero hn)).trans_le
    (hs_int.summable.le_tsum n fun j _ => mul_nonneg (coeff_pos j).le (sq_nonneg _))

private def negJ (x : J) : J := ⟨-(x : ℝ), by
  obtain ⟨h₁, h₂⟩ := x.2
  exact ⟨by linarith, by linarith⟩⟩

private def reflection : A :=
  ContinuousMap.compCLM ℝ ℝ ⟨negJ, by unfold negJ; fun_prop⟩

@[simp] private lemma reflection_apply (f : V) (x : J) : reflection f x = f (negJ x) := rfl

private lemma int_reflection (f : V) :
    (∫ x, f (negJ x) ∂vol) = ∫ x, f x ∂vol := by
  have he (x : J) : f (negJ x) = extend f (-(x : ℝ)) := by
    exact (congrArg f (clamp_mem _ (negJ x).2)).symm
  have hf (x : J) : f x = extend f x :=
    (congrArg f (clamp_mem _ x.2)).symm
  simp_rw [he, hf]
  rw [int_restrict (fun x => extend f (-x)), int_restrict (extend f)]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (f := extend f) (a := (-1 : ℝ)) (b := 1))

private lemma reflect_one : reflection (1 : V) = 1 := by ext x; rfl

private lemma reflect_c : reflection c = c := by
  ext x
  change Real.cos (w * -(x : ℝ)) = Real.cos (w * x)
  rw [mul_neg, Real.cos_neg]

private lemma pairing_s_even (f : V) (hf : reflection f = f) : pairing s f = 0 := by
  have h := int_reflection (s * f)
  have he (x : J) : f (negJ x) = f x := ContinuousMap.congr_fun hf x
  have hs (x : J) : s (negJ x) = -s x := by
    change Real.sin (w * -(x : ℝ)) = -Real.sin (w * x)
    rw [mul_neg, Real.sin_neg]
  simp only [ContinuousMap.mul_apply, he, hs, neg_mul, integral_neg] at h
  simp only [pairing_apply]
  linarith

private lemma G_reflect : Commute reflection G := by
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousMap.ext
  intro x
  change G f (negJ x) = G (reflection f) x
  rw [G_apply, G_apply]
  let g : V := ⟨fun y => gauss ((x : ℝ) - y) * f (negJ y), by
    have hh : Continuous (fun y => f (negJ y)) := (reflection f).continuous
    exact (gauss_cont.comp (by fun_prop)).mul hh⟩
  have h := int_reflection g
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hy : negJ (negJ y) = y := Subtype.ext (neg_neg _)
  change gauss (-(x : ℝ) - y) * f y =
    gauss ((x : ℝ) - -(y : ℝ)) * f (negJ (negJ y))
  rw [hy]
  unfold gauss
  rw [show (-(x : ℝ) - y)^2 = ((x : ℝ) - -(y : ℝ))^2 by ring]

private def rankOne (f : V) : A := (pairing f).smulRight f

private lemma rankOne_apply (f g : V) : rankOne f g = pairing f g • f := rfl

private def T (δ : ℝ) : A := (2 : ℝ) • rankOne 1 + rankOne c + rankOne s + δ • G

private lemma T_apply (δ : ℝ) (f : V) :
    T δ f = (2 * pairing 1 f) • (1 : V) + pairing c f • c + pairing s f • s + δ • G f := by
  simp only [T, add_apply, smul_apply, rankOne_apply,
    smul_smul]

private lemma T_form (δ : ℝ) (f g : V) : pairing f (T δ g) =
    2 * pairing 1 f * pairing 1 g + pairing c f * pairing c g +
      pairing s f * pairing s g + δ * pairing f (G g) := by
  rw [T_apply]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [pairing_comm f 1, pairing_comm f c, pairing_comm f s]
  ring

private lemma T_symm (δ : ℝ) (f g : V) : pairing f (T δ g) = pairing g (T δ f) := by
  rw [T_form, T_form, G_symm f g]
  ring

private lemma eigen_ortho {δ μ ν : ℝ} {f g : V}
    (hf : T δ f = μ • f) (hg : T δ g = ν • g) (hne : μ ≠ ν) : pairing f g = 0 := by
  have h := T_symm δ f g
  rw [hf, hg, map_smul, map_smul, pairing_comm g f] at h
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
  simp only [smul_eq_mul] at h
  linarith only [h, show (μ - ν) * pairing f g = μ * pairing f g - ν * pairing f g by ring]

private lemma T_small {δ : ℝ} (hd : 0 ≤ δ) (hcut : pairing s s + 2 * δ < 1)
    {f : V} (h₁ : pairing 1 f = 0) (hc : pairing c f = 0) :
    pairing f (T δ f) ≤ pairing f f := by
  rw [T_form, h₁, hc]
  simp only [mul_zero, zero_add]
  have h₀ := pair_self_nonneg f
  have hG := mul_le_mul_of_nonneg_left (G_form_le f) hd
  have hs := pair_cauchy s f
  calc
    pairing s f * pairing s f + δ * pairing f (G f) ≤
        (pairing s s + 2 * δ) * pairing f f := by nlinarith only [hG, hs]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut.le h₀

private def kernel (δ t : ℝ) : ℝ := 2 + Real.cos (w * t) + δ * gauss t

private lemma kernel_int (δ : ℝ) (f : V) (x : J) :
    T δ f x = ∫ y : J, kernel δ ((x : ℝ) - y) * f y ∂vol := by
  rw [T_apply, ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.add_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, mul_one]
  rw [pairing_apply, pairing_apply, pairing_apply, G_apply]
  simp only [ContinuousMap.one_apply, one_mul]
  rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
  have hf₁ : Integrable (fun y : J => 2 * f y) vol := cint (continuous_const.mul f.continuous)
  have hfc : Integrable (fun y : J => c y * f y * c x) vol :=
    cint ((c.continuous.mul f.continuous).mul continuous_const)
  have hfs : Integrable (fun y : J => s y * f y * s x) vol :=
    cint ((s.continuous.mul f.continuous).mul continuous_const)
  have hfG : Integrable (fun y : J => δ * (gauss ((x : ℝ) - y) * f y)) vol :=
    cint (continuous_const.mul ((gauss_cont.comp (by fun_prop)).mul f.continuous))
  have h12 : Integrable (fun y : J => 2 * f y + c y * f y * c x) vol := hf₁.add hfc
  have h123 : Integrable (fun y : J => 2 * f y + c y * f y * c x + s y * f y * s x) vol :=
    h12.add hfs
  rw [← integral_add hf₁ hfc, ← integral_add h12 hfs, ← integral_add h123 hfG]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hc : c x = Real.cos (w * x) := rfl
  have hcy : c y = Real.cos (w * y) := rfl
  have hs : s x = Real.sin (w * x) := rfl
  have hsy : s y = Real.sin (w * y) := rfl
  dsimp only
  rw [hc, hcy, hs, hsy]
  unfold kernel
  rw [mul_sub, Real.cos_sub]
  ring

private lemma kernel_int_restrict (δ : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (x : J) :
    T δ (restrict f hf) x = integralOp (kernel δ) f x := by
  rw [kernel_int]
  exact int_restrict (fun y => kernel δ ((x : ℝ) - y) * f y)

private lemma kernel_spd {δ : ℝ} (hδ : 0 < δ) : IsStrictlyPositiveDefinite (kernel δ) := by
  intro f hf hne
  let g := restrict f hf
  have hg : g ≠ 0 := by
    obtain ⟨x, hx, hfx⟩ := hne
    exact fun h => hfx (ContinuousMap.congr_fun h ⟨x, hx⟩)
  have he : pairing g (T δ g) =
      ∫ x in (-1 : ℝ)..1, f x * integralOp (kernel δ) f x := by
    simp only [pairing_apply]
    have hn (x : J) : T δ g x = integralOp (kernel δ) f x := kernel_int_restrict δ f hf x
    simp_rw [hn]
    exact int_restrict (fun x => f x * integralOp (kernel δ) f x)
  rw [← he, T_form]
  have hG := gauss_form_pos hg
  nlinarith only [mul_pos hδ hG, sq_nonneg (pairing 1 g), sq_nonneg (pairing c g),
    sq_nonneg (pairing s g)]

private def L (δ μ : ℝ) : A := μ • (1 : A) - δ • G

private def R (δ μ : ℝ) : A := Ring.inverse (L δ μ)

private lemma L_unit {δ μ : ℝ} (h : ‖δ • G‖ < ‖μ‖) : IsUnit (L δ μ) := by
  have hu := spectrum.mem_resolventSet_of_norm_lt (A := A) (𝕜 := ℝ) h
  change IsUnit (algebraMap ℝ A μ - δ • G) at hu
  rw [Algebra.algebraMap_eq_smul_one] at hu
  exact hu

private lemma L_reflect (δ μ : ℝ) : Commute reflection (L δ μ) := by
  apply ContinuousLinearMap.ext
  intro f
  change reflection (L δ μ f) = L δ μ (reflection f)
  have he := congrArg (fun a : A => a f) G_reflect.eq
  change reflection (G f) = G (reflection f) at he
  simp [L, map_sub, map_smul, he]

private lemma R_even {δ μ : ℝ} (h : IsUnit (L δ μ)) {f : V} (hf : reflection f = f) :
    reflection (R δ μ f) = R δ μ f := by
  obtain ⟨u, hu⟩ := h
  have hh := L_reflect δ μ
  rw [← hu] at hh
  have hc := hh.units_inv_right.eq
  unfold R
  rw [← hu, Ring.inverse_unit]
  change ((reflection * (↑u⁻¹ : A)) f) = (↑u⁻¹ : A) f
  rw [hc]
  exact congrArg (fun x => (↑u⁻¹ : A) x) hf

private lemma LR_apply {δ μ : ℝ} (h : IsUnit (L δ μ)) (f : V) :
    L δ μ (R δ μ f) = f := by
  have he := Ring.mul_inverse_cancel _ h
  exact congrArg (fun a : A => a f) he

private lemma L_apply (δ μ : ℝ) (f : V) : L δ μ f = μ • f - δ • G f := by
  simp [L]

private lemma R_contAt {δ μ : ℝ} (h : IsUnit (L δ μ)) :
    ContinuousAt (fun p : ℝ × ℝ => R p.1 p.2) (δ, μ) := by
  obtain ⟨u, hu⟩ := h
  have hc : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by unfold L; fun_prop
  have hi : ContinuousAt (Ring.inverse : A → A) (L δ μ) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt (R := A) u
  have ht := hi.comp (f := fun p : ℝ × ℝ => L p.1 p.2) (hc.continuousAt (x := (δ, μ)))
  exact ht

private def u (δ μ : ℝ) : V := R δ μ ((2 : ℝ) • (1 : V))
private def v (δ μ : ℝ) : V := R δ μ c

private def determinant (δ μ : ℝ) : ℝ :=
  (1 - pairing 1 (u δ μ)) * (1 - pairing c (v δ μ)) -
    pairing 1 (v δ μ) * pairing c (u δ μ)

private lemma det_contAt {δ μ : ℝ} (h : IsUnit (L δ μ)) :
    ContinuousAt (fun p : ℝ × ℝ => determinant p.1 p.2) (δ, μ) := by
  have hr := R_contAt h
  have hu : ContinuousAt (fun p : ℝ × ℝ => u p.1 p.2) (δ, μ) := hr.clm_apply continuousAt_const
  have hv : ContinuousAt (fun p : ℝ × ℝ => v p.1 p.2) (δ, μ) := hr.clm_apply continuousAt_const
  have h₁ := (pairing (1 : V)).continuous
  have hc := (pairing c).continuous
  exact ((continuousAt_const.sub (h₁.continuousAt.comp hu)).mul
      (continuousAt_const.sub (hc.continuousAt.comp hv))).sub
    ((h₁.continuousAt.comp hv).mul (hc.continuousAt.comp hu))

private lemma L_zero_unit {μ : ℝ} (hμ : 0 < μ) : IsUnit (L 0 μ) := by
  apply L_unit
  rw [show (0 : ℝ) • G = 0 from zero_smul ℝ G, ContinuousLinearMap.opNorm_zero,
    Real.norm_of_nonneg hμ.le]
  exact hμ

private lemma R_zero {μ : ℝ} (hμ : 0 < μ) : R 0 μ = μ⁻¹ • (1 : A) := by
  let i : A := μ⁻¹ • (1 : A)
  have he : L 0 μ * i = (1 : A) := by
    ext f x
    simp [L, i, hμ.ne']
  have hr := Ring.inverse_mul_cancel _ (L_zero_unit hμ)
  change R 0 μ * L 0 μ = 1 at hr
  change R 0 μ = i
  calc
    R 0 μ = R 0 μ * (L 0 μ * i) := by rw [he, mul_one]
    _ = i := by rw [← mul_assoc, hr, one_mul]

private lemma det_zero_param {μ : ℝ} (hμ : 0 < μ) :
    determinant 0 μ = ((μ - 4) * (μ - (1 + 1 / (2 * w))) - 4 / w^2) / μ^2 := by
  unfold determinant u v
  rw [R_zero hμ]
  simp only [smul_apply, one_apply_eq_self,
    map_smul, smul_eq_mul, p11, pcc]
  rw [pairing_comm (1 : V) c, pc1]
  field_simp [hμ.ne', w_pos.ne']
  nlinarith only [sin_w_sq]

private lemma det_at_one : 0 < determinant 0 1 := by
  rw [det_zero_param zero_lt_one]
  rw [show (((1 : ℝ) - 4) * (1 - (1 + 1 / (2 * w))) - 4 / w^2) / 1^2 =
      (3 * w - 8) / (2 * w^2) by
    field_simp [w_pos.ne']
    ring]
  exact div_pos (by linarith [w_gt]) (mul_pos zero_lt_two (sq_pos_of_pos w_pos))

private lemma det_at_two : determinant 0 2 < 0 := by
  rw [det_zero_param zero_lt_two]
  have hw : 0 < 2 * w := mul_pos zero_lt_two w_pos
  have h : 1 / (2 * w) < 1 := (div_lt_iff₀ hw).mpr (by linarith [w_gt])
  have h' : (0 : ℝ) < 4 / w^2 := div_pos (by norm_num) (sq_pos_of_pos w_pos)
  apply div_neg_of_neg_of_pos _ (by norm_num)
  linarith

private lemma det_at_six : 0 < determinant 0 6 := by
  rw [det_zero_param (by norm_num : (0 : ℝ) < 6)]
  have hw : 0 < 2 * w := mul_pos zero_lt_two w_pos
  have h : 1 / (2 * w) < 1 := (div_lt_iff₀ hw).mpr (by linarith [w_gt])
  have h' : (4 : ℝ) / w^2 < 1 := (div_lt_iff₀ (sq_pos_of_pos w_pos)).mpr (by nlinarith [w_gt, sq_nonneg (w - 2)])
  apply div_pos _ (by norm_num)
  linarith

private lemma det_choose : ∃ δ : ℝ, 0 < δ ∧ δ * 2 < 1 ∧ pairing s s + 2 * δ < 1 ∧
    0 < determinant δ 1 ∧ determinant δ 2 < 0 ∧ 0 < determinant δ 6 := by
  have hc (μ : ℝ) (hμ : 0 < μ) : ContinuousAt (fun δ => determinant δ μ) 0 := by
    have hcomp : ContinuousAt (fun δ : ℝ => (δ, μ)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have ht := (det_contAt (L_zero_unit hμ)).comp (f := fun δ : ℝ => (δ, μ)) hcomp
    exact ht
  have h1 := continuousAt_const.eventually_lt (hc 1 zero_lt_one) det_at_one
  have h2 := (hc 2 zero_lt_two).eventually_lt continuousAt_const det_at_two
  have h6 := continuousAt_const.eventually_lt (hc 6 (by norm_num)) det_at_six
  have hb : ∀ᶠ δ : ℝ in 𝓝 0, δ * 2 < 1 :=
    (show ContinuousAt (fun δ : ℝ => δ * 2) 0 by fun_prop).eventually_lt continuousAt_const
      (by norm_num)
  have hs : ∀ᶠ δ : ℝ in 𝓝 0, pairing s s + 2 * δ < 1 :=
    (show ContinuousAt (fun δ : ℝ => pairing s s + 2 * δ) 0 by fun_prop).eventually_lt
      continuousAt_const (by
        rw [pss]
        have : 0 < 1 / (2 * w) := div_pos zero_lt_one (mul_pos zero_lt_two w_pos)
        linarith)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hall := hp.and ((hb.and (hs.and (h1.and (h2.and h6)))).filter_mono nhdsWithin_le_nhds)
  have := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  exact hall.exists

private lemma two_by_two {a b d e : ℝ} (h : a * e - b * d = 0) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ a * x = b * y ∧ e * y = d * x := by
  by_cases hab : b ≠ 0 ∨ a ≠ 0
  · exact ⟨b, a, hab, mul_comm _ _, by linarith only [h, mul_comm e a, mul_comm d b]⟩
  by_cases hde : e ≠ 0 ∨ d ≠ 0
  · exact ⟨e, d, hde, by linarith only [h], mul_comm _ _⟩
  push Not at hab hde
  exact ⟨1, 0, Or.inl one_ne_zero, by simp [hab], by simp [hde]⟩

private lemma eigen_of_det {δ μ : ℝ} (hunit : IsUnit (L δ μ))
    (hdet : determinant δ μ = 0) :
    ∃ f : V, f ≠ 0 ∧ T δ f = μ • f ∧ reflection f = f := by
  obtain ⟨a, b, hab, h₁, h₂⟩ := two_by_two hdet
  let f := a • u δ μ + b • v δ μ
  have huv : reflection (u δ μ) = u δ μ := R_even hunit (by rw [map_smul, reflect_one])
  have hvv : reflection (v δ μ) = v δ μ := R_even hunit reflect_c
  have hef : reflection f = f := by simp only [f, map_add, map_smul, huv, hvv]
  have ha : pairing 1 f = a := by
    simp only [f, map_add, map_smul, smul_eq_mul]
    linarith only [h₁, show (1 - pairing 1 (u δ μ)) * a =
        a - a * pairing 1 (u δ μ) by ring, mul_comm (pairing 1 (v δ μ)) b]
  have hb : pairing c f = b := by
    simp only [f, map_add, map_smul, smul_eq_mul]
    linarith only [h₂, show (1 - pairing c (v δ μ)) * b =
        b - b * pairing c (v δ μ) by ring, mul_comm (pairing c (u δ μ)) a]
  have hn : f ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ha hb
    exact hab.elim (fun h => h ha.symm) (fun h => h hb.symm)
  refine ⟨f, hn, ?_, hef⟩
  have hf : L δ μ f = (2 * a) • (1 : V) + b • c := by
    simp only [f, map_add, map_smul, u, v, LR_apply hunit, smul_smul, mul_comm a]
  rw [L_apply] at hf
  rw [T_apply, ha, hb, pairing_s_even f hef, zero_smul, add_zero, ← hf, sub_add_cancel]

private lemma find_even_pair {δ : ℝ} (hd : 0 < δ) (hδ : δ * 2 < 1)
    (h1 : 0 < determinant δ 1) (h2 : determinant δ 2 < 0) (h6 : 0 < determinant δ 6) :
    ∃ μ₁ μ₂ : ℝ, μ₂ ∈ Ioo (1 : ℝ) 2 ∧ μ₁ ∈ Ioo (2 : ℝ) 6 ∧
      ∃ f₁ f₂ : V, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ T δ f₁ = μ₁ • f₁ ∧ T δ f₂ = μ₂ • f₂ ∧
      reflection f₁ = f₁ ∧ reflection f₂ = f₂ := by
  have hu (μ : ℝ) (hμ : 1 ≤ μ) : IsUnit (L δ μ) := by
    apply L_unit
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ μ)]
    refine (ContinuousLinearMap.opNorm_smul_le δ G).trans_lt ?_
    rw [Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left G_norm hd.le).trans_lt (hδ.trans_le hμ)
  have hc : ContinuousOn (determinant δ) (Ici 1) := by
    intro μ hμ
    exact ((det_contAt (hu μ hμ)).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have h12 := intermediate_value_Icc' (a := (1 : ℝ)) (b := 2) (by norm_num)
    (hc.mono fun _ hx => hx.1) (show (0 : ℝ) ∈ Icc (determinant δ 2) (determinant δ 1)
      from ⟨h2.le, h1.le⟩)
  have h26 := intermediate_value_Icc (a := (2 : ℝ)) (b := 6) (by norm_num)
    (hc.mono fun _ hx => (by norm_num : (1 : ℝ) ≤ 2).trans hx.1)
    (show (0 : ℝ) ∈ Icc (determinant δ 2) (determinant δ 6) from ⟨h2.le, h6.le⟩)
  obtain ⟨μ₂, hm₂, e₂⟩ := h12
  obtain ⟨μ₁, hm₁, e₁⟩ := h26
  refine ⟨μ₁, μ₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hm₂.1.lt_of_ne (by rintro rfl; exact h1.ne' e₂)
  · exact hm₂.2.lt_of_ne (by rintro rfl; exact h2.ne e₂)
  · exact hm₁.1.lt_of_ne (by rintro rfl; exact h2.ne e₁)
  · exact hm₁.2.lt_of_ne (by rintro rfl; exact h6.ne' e₁)
  · obtain ⟨f₁, hf₁, hf₁', he₁⟩ := eigen_of_det (hu μ₁ ((by norm_num : (1 : ℝ) ≤ 2).trans hm₁.1)) e₁
    obtain ⟨f₂, hf₂, hf₂', he₂⟩ := eigen_of_det (hu μ₂ hm₂.1) e₂
    exact ⟨f₁, f₂, hf₁, hf₂, hf₁', hf₂', he₁, he₂⟩

/-- Above the cutoff, the two even moments distinguish any orthogonal family of eigenvectors. -/
private lemma no_three {δ : ℝ} (hd : 0 ≤ δ) (hcut : pairing s s + 2 * δ < 1)
    (e : Fin 3 → V) (μ : Fin 3 → ℝ)
    (hne : ∀ i, e i ≠ 0) (hμ : ∀ i, 1 < μ i)
    (hEig : ∀ i, T δ (e i) = μ i • e i)
    (hOrth : ∀ i j, i ≠ j → pairing (e i) (e j) = 0) : False := by
  let M := (pairing (1 : V)).prod (pairing c)
  have hi : LinearIndependent ℝ (fun i => M (e i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let z := ∑ j : Fin 3, a j • e j
    have hz : M z = 0 := by simpa only [z, map_sum, map_smul] using ha
    have hm (j : Fin 3) : pairing (e j) z = a j * pairing (e j) (e j) := by
      simp only [z, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        rw [hOrth j k hkj.symm, mul_zero]
      · simp
    have ht : T δ z = ∑ j : Fin 3, (a j * μ j) • e j := by
      simp only [z, map_sum, map_smul, hEig, smul_smul]
    have hq : pairing z (T δ z) ≤ pairing z z :=
      T_small hd hcut (congrArg Prod.fst hz) (congrArg Prod.snd hz)
    have h₁ : pairing z (T δ z) =
        ∑ j : Fin 3, μ j * (a j)^2 * pairing (e j) (e j) := by
      rw [ht, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, pairing_comm z, hm, smul_eq_mul]
      ring
    have h₂ : pairing z z = ∑ j : Fin 3, (a j)^2 * pairing (e j) (e j) := by
      conv_lhs => rhs; unfold z
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, pairing_comm z, hm, smul_eq_mul]
      ring
    rw [h₁, h₂] at hq
    have hl : (∑ j : Fin 3, (μ j - 1) * (a j)^2 * pairing (e j) (e j)) ≤ 0 := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      exact sub_nonpos.mpr hq
    have hn (j : Fin 3) : 0 ≤ (μ j - 1) * (a j)^2 * pairing (e j) (e j) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hμ j).le) (sq_nonneg _)) (pair_self_nonneg _)
    by_contra hai
    have hp : 0 < (μ i - 1) * (a i)^2 * pairing (e i) (e i) :=
      mul_pos (mul_pos (sub_pos.mpr (hμ i)) (sq_pos_of_ne_zero hai)) (pairing_self_pos (hne i))
    exact (not_lt_of_ge hl) (hp.trans_le (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)))
  have hh := hi.fintype_card_le_finrank
  norm_num [Module.finrank_prod] at hh

private lemma no_orthogonal_triple {δ a b d : ℝ} (hd : 0 ≤ δ)
    (hcut : pairing s s + 2 * δ < 1) {f g h : V}
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (ha : 1 < a) (hb : 1 < b) (hd' : 1 < d)
    (ef : T δ f = a • f) (eg : T δ g = b • g) (eh : T δ h = d • h)
    (hp : pairing f g = 0) (hq : pairing f h = 0) (hr : pairing g h = 0) : False := by
  apply no_three hd hcut ![f, g, h] ![a, b, d]
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | assumption |
      (rw [pairing_comm]; assumption)

private lemma above_simple {δ a b : ℝ} (hd : 0 ≤ δ)
    (hcut : pairing s s + 2 * δ < 1) (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    {f g h : V} (hf : f ≠ 0) (hh : h ≠ 0) (ef : T δ f = a • f)
    (eg : T δ g = a • g) (eh : T δ h = b • h) : ∃ t : ℝ, g = t • f := by
  let t := pairing f g / pairing f f
  let r := g - t • f
  have er : T δ r = a • r := by
    simp only [r, map_sub, map_smul, eg, ef, smul_sub, smul_smul, mul_comm t a]
  have hfr : pairing f r = 0 := by
    simp only [r, t, map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ (pairing_self_pos hf).ne', sub_self]
  have hr : r = 0 := by
    by_contra hr
    exact no_orthogonal_triple hd hcut hf hr hh ha ha hb ef er eh hfr
      (eigen_ortho ef eh hab) (eigen_ortho er eh hab)
  exact ⟨t, sub_eq_zero.mp hr⟩

private lemma to_Eigen {δ μ : ℝ} {f : V} (hf : f ≠ 0) (he : T δ f = μ • f) :
    IsEigenfunction (kernel δ) μ (extend f) := by
  refine ⟨extend_cont f, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (ContinuousMap.ext h)
    exact ⟨x, x.2, by simpa [extend, clamp_mem _ x.2] using hx⟩
  · intro x hx
    have hr : restrict (extend f) (extend_cont f) = f := by
      ext y
      exact congrArg f (clamp_mem _ y.2)
    have hh := kernel_int_restrict δ (extend f) (extend_cont f) ⟨x, hx⟩
    rw [hr, he] at hh
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, extend, clamp_mem x hx] using hh.symm

private lemma from_Eigen {δ μ : ℝ} {f : ℝ → ℝ} (h : IsEigenfunction (kernel δ) μ f) :
    restrict f h.1 ≠ 0 ∧ T δ (restrict f h.1) = μ • restrict f h.1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hfx⟩ := h.2.1
    exact fun hz => hfx (ContinuousMap.congr_fun hz ⟨x, hx⟩)
  · ext x
    rw [kernel_int_restrict]
    exact h.2.2 x x.2

private lemma extend_even {f : V} (h : reflection f = f) : IsEvenOn (extend f) := by
  intro x hx
  let y : J := ⟨x, hx⟩
  have he : f (negJ y) = f y := ContinuousMap.congr_fun h y
  have hy : -x ∈ J := (negJ y).2
  simpa only [extend, clamp_mem _ hx, clamp_mem _ hy, negJ, y] using he

private lemma not_odd {f : V} (hn : f ≠ 0) (he : IsEvenOn (extend f)) :
    ¬ IsOddOn (extend f) := by
  intro ho
  apply hn
  ext x
  have ha := he x x.2
  have hb := ho x x.2
  have hz : extend f x = 0 := by linarith only [ha, hb]
  change f x = 0
  simpa only [extend, clamp_mem _ x.2] using hz

private lemma simple_Eigen {δ a b : ℝ} (hd : 0 ≤ δ) (hcut : pairing s s + 2 * δ < 1)
    (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) {f h : V}
    (hf : f ≠ 0) (hh : h ≠ 0) (ef : T δ f = a • f) (eh : T δ h = b • h) :
    IsSimpleEigenvalue (kernel δ) a := by
  refine ⟨⟨extend f, to_Eigen hf ef⟩, ?_⟩
  intro p q hp hq
  obtain ⟨hnp, hep⟩ := from_Eigen hp
  obtain ⟨_, heq⟩ := from_Eigen hq
  obtain ⟨t, ht⟩ := above_simple hd hcut ha hb hab hnp hh hep heq eh
  exact ⟨t, fun x hx => ContinuousMap.congr_fun ht ⟨x, hx⟩⟩

end

end OMA.P146505

open OMA.P146505 OMA.S_mo_146505 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146505.main) := by
  intro h
  obtain ⟨δ, hd, hd', hcut, h1, h2, h6⟩ := det_choose
  obtain ⟨a, b, hb, ha, f, g, hf, hg, ef, eg, he, he'⟩ :=
    find_even_pair hd hd' h1 h2 h6
  have hab : b < a := hb.2.trans ha.1
  have ha' : 1 < a := (by norm_num : (1 : ℝ) < 2).trans ha.1
  have hsm : ContDiff ℝ ⊤ (kernel δ) := by unfold kernel gauss; fun_prop
  have hev (x : ℝ) : kernel δ (-x) = kernel δ x := by
    simp [kernel, gauss, Real.cos_neg]
  have hpos (x : ℝ) : 0 < kernel δ x := by
    unfold kernel gauss
    linarith only [Real.neg_one_le_cos (w * x), mul_pos hd (Real.exp_pos (-x^2))]
  have hcon : ∀ μ, b < μ → μ < a → ¬ IsEigenvalue (kernel δ) μ := by
    rintro μ hbμ hμa ⟨p, hp⟩
    obtain ⟨hn, ep⟩ := from_Eigen hp
    exact no_orthogonal_triple hd.le hcut hf hg hn ha' hb.1 (hb.1.trans hbμ) ef eg ep
      (eigen_ortho ef eg hab.ne') (eigen_ortho ef ep hμa.ne') (eigen_ortho eg ep hbμ.ne)
  have hs₁ := simple_Eigen hd.le hcut ha' hb.1 hab.ne' hf hg ef eg
  have hs₂ := simple_Eigen hd.le hcut hb.1 ha' hab.ne hg hf eg ef
  have hh := h (kernel δ) hsm hev hpos (kernel_spd hd) a b (zero_lt_one.trans hb.1) hab
    hs₁ hs₂ hcon (extend f) (extend g) (to_Eigen hf ef) (to_Eigen hg eg)
  exact not_odd hg (extend_even he') (hh.mp (extend_even he))
