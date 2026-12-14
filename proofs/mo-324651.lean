import OMAStatements.S_mo_324651
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal InnerProductSpace BoundedContinuousFunction

namespace Q324651
open OMA.S_mo_324651

noncomputable section

lemma P_eq_setIntegral (w : L2I) (x : I) : primitive w x = ∫ t in Iic x, w t := by
  unfold primitive cut
  exact L2.inner_indicatorConstLp_one _ _ w

lemma cut_inner (x y : I) : ⟪cut x, cut y⟫_ℂ = ((min (x : ℝ) y : ℝ) : ℂ) := by
  have h1 := P_eq_setIntegral (cut y) x
  unfold primitive at h1
  rw [h1]
  have h2 : (cut y : I → ℂ) =ᵐ[volume] (Iic y).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  rw [setIntegral_congr_ae measurableSet_Iic (h2.mono fun t ht _ => ht),
    setIntegral_indicator measurableSet_Iic, setIntegral_const, Iic_inter_Iic,
    measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal (min x y).2.1]
  simp

lemma norm_cut_sq (x : I) : ‖cut x‖ ^ 2 = (x : ℝ) := by
  have h := cut_inner x x
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [min_self] at h
  have h' := congrArg Complex.re h
  simpa [← Complex.ofReal_pow] using h'

lemma norm_cut_sub_sq (x y : I) : ‖cut x - cut y‖ ^ 2 = |(x : ℝ) - y| := by
  rw [@norm_sub_sq ℂ, norm_cut_sq, norm_cut_sq, cut_inner]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

lemma norm_cut_sub (x y : I) : ‖cut x - cut y‖ = Real.sqrt |(x : ℝ) - y| := by
  rw [← norm_cut_sub_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_cut_le (x : I) : ‖cut x‖ ≤ 1 := by
  have h := norm_cut_sq x
  have : ‖cut x‖ ^ 2 ≤ 1 ^ 2 := by rw [h]; simpa using x.2.2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 this

lemma P_bound (w : L2I) (x : I) : ‖primitive w x‖ ≤ ‖w‖ := by
  unfold primitive
  calc ‖⟪cut x, w⟫_ℂ‖ ≤ ‖cut x‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖w‖ := by gcongr; exact norm_cut_le x
    _ = ‖w‖ := one_mul _

lemma P_lip (w : L2I) (x y : I) :
    ‖primitive w x - primitive w y‖ ≤ Real.sqrt |(x : ℝ) - y| * ‖w‖ := by
  unfold primitive
  rw [← inner_sub_left, ← norm_cut_sub]
  exact norm_inner_le_norm _ _

lemma P_cont (w : L2I) : Continuous (primitive w) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨(ε / (‖w‖ + 1)) ^ 2, by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have h1 := P_lip w y x
  have hd : |(y : ℝ) - x| < (ε / (‖w‖ + 1)) ^ 2 := by
    rw [Subtype.dist_eq, Real.dist_eq] at hy; exact hy
  have h2 : Real.sqrt |(y : ℝ) - x| < ε / (‖w‖ + 1) := by
    rw [show ε / (‖w‖ + 1) = Real.sqrt ((ε / (‖w‖ + 1)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (abs_nonneg _) hd
  calc ‖primitive w y - primitive w x‖ ≤ Real.sqrt |(y : ℝ) - x| * ‖w‖ := h1
    _ ≤ ε / (‖w‖ + 1) * ‖w‖ := by gcongr
    _ < ε / (‖w‖ + 1) * (‖w‖ + 1) := by gcongr; linarith
    _ = ε := by field_simp

/-- the primitive as a bounded continuous function -/
def PCl : L2I →ₗ[ℂ] (I →ᵇ ℂ) where
  toFun w := BoundedContinuousFunction.mkOfCompact ⟨primitive w, P_cont w⟩
  map_add' u v := by
    ext x; simp [primitive, inner_add_right]
  map_smul' c u := by
    ext x; simp [primitive, inner_smul_right]

lemma PCl_apply (w : L2I) (x : I) : PCl w x = primitive w x := rfl

def PC : L2I →L[ℂ] (I →ᵇ ℂ) :=
  PCl.mkContinuous 1 (fun w => by
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro x
    exact P_bound w x)

lemma PC_apply (w : L2I) (x : I) : PC w x = primitive w x := rfl

def J0 : L2I →L[ℂ] L2I := (BoundedContinuousFunction.toLp 2 volume ℂ).comp PC

lemma J0_ae (w : L2I) : (J0 w : I → ℂ) =ᵐ[volume] primitive w :=
  BoundedContinuousFunction.coeFn_toLp _ _ _ _

instance volI_openPos : (volume : Measure I).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have key : ∀ p q : I, (p : ℝ) < q → (∀ t : I, (p : ℝ) ≤ t → (t : ℝ) ≤ q → t ∈ U) →
      volume U ≠ 0 := by
    intro p q hpq hsub hzero
    have h1 : volume (Icc p q) ≤ volume U := measure_mono (fun t ht => hsub t ht.1 ht.2)
    rw [unitInterval.volume_Icc, hzero] at h1
    simp at h1
    have : (q : ℝ) ≤ p := h1
    linarith
  have hin : ∀ t : I, |(t : ℝ) - x| < ε → t ∈ U := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; exact ht
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by have := min_le_left (ε / 2) (1 / 2); linarith
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  have hx0 := x.2.1
  have hx1 := x.2.2
  by_cases h : (x : ℝ) + δ ≤ 1
  · refine key x ⟨(x : ℝ) + δ, by linarith, h⟩ (by simp; linarith) (fun t h1 h2 => hin t ?_)
    simp at h2
    rw [abs_lt]; constructor <;> linarith
  · push Not at h
    refine key ⟨(x : ℝ) - δ, by linarith, by linarith⟩ x (by simp; linarith)
      (fun t h1 h2 => hin t ?_)
    simp at h1
    rw [abs_lt]; constructor <;> linarith

lemma J0_inj {w : L2I} (h : J0 w = 0) : ∀ x, primitive w x = 0 := by
  have : PC w = 0 := by
    apply BoundedContinuousFunction.toLp_injective (E := ℂ) (p := 2) volume (𝕜 := ℂ)
    simpa [J0] using h
  intro x
  rw [← PC_apply, this]; rfl

lemma Iic_one_univ : (Iic (1 : I)) = univ :=
  eq_univ_of_forall (fun t => by show (t : ℝ) ≤ 1; exact t.2.2)

lemma P_inj {w : L2I} (h : ∀ x, primitive w x = 0) : w = 0 := by
  have hint : Integrable (w : I → ℂ) volume := (Lp.memLp w).integrable one_le_two
  have htot : ∫ t, w t = 0 := by
    rw [← setIntegral_univ, ← Iic_one_univ, ← P_eq_setIntegral]; exact h 1
  have hall : ∀ s : Set I, MeasurableSet s → ∫ t in s, w t = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic I)) isPiSystem_Iic with
    | empty => simp
    | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      rw [← P_eq_setIntegral]; exact h x
    | compl s hs ihs =>
      have := integral_add_compl hs hint
      rw [ihs, htot, zero_add] at this
      exact this
    | iUnion g g_disj g_meas hg =>
      simp [integral_iUnion g_meas g_disj hint.integrableOn, hg]
  have hae : (w : I → ℂ) =ᵐ[volume] 0 :=
    hint.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => hall s hs)
  exact Lp.eq_zero_iff_ae_eq_zero.2 hae

lemma PC_compact : IsCompactOperator PC := by
  let A : Set (I →ᵇ ℂ) := PC '' Metric.ball 0 1
  have hA : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall _ _) A
    · rintro f x ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, PC_apply]
      exact (P_bound w x).trans (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le)
    · intro x0
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, by positivity, fun y hy f => ?_⟩
      obtain ⟨f, w, hw, rfl⟩ := f
      rw [Metric.mem_ball, dist_zero_right] at hw
      show dist (PC w x0) (PC w y) < ε
      rw [dist_eq_norm, PC_apply, PC_apply]
      have hd : |(x0 : ℝ) - y| < ε ^ 2 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hy; exact hy
      have h2 : Real.sqrt |(x0 : ℝ) - y| < ε := by
        rw [show ε = Real.sqrt (ε ^ 2) by rw [Real.sqrt_sq hε.le]]
        exact Real.sqrt_lt_sqrt (abs_nonneg _) hd
      calc ‖primitive w x0 - primitive w y‖ ≤ Real.sqrt |(x0 : ℝ) - y| * ‖w‖ := P_lip w x0 y
        _ ≤ Real.sqrt |(x0 : ℝ) - y| * 1 := by gcongr
        _ < ε := by rw [mul_one]; exact h2
  exact ⟨closure A, hA, Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos)
    (fun w hw => subset_closure ⟨w, hw, rfl⟩)⟩

lemma J0_compact : IsCompactOperator J0 :=
  PC_compact.clm_comp (BoundedContinuousFunction.toLp 2 volume ℂ)

end

end Q324651

namespace Q324651
open OMA.S_mo_324651
noncomputable section

lemma inner_L2 (f g : L2I) : ⟪f, g⟫_ℂ = ∫ x, star (f x) * g x := by
  rw [L2.inner_def]
  congr 1
  ext x
  simp [mul_comm]

lemma int_eq_P1 (w : L2I) : ∫ t, w t = primitive w 1 := by
  rw [← setIntegral_univ, ← Iic_one_univ, ← P_eq_setIntegral]

lemma L2_integrable (w : L2I) : Integrable (w : I → ℂ) volume :=
  (Lp.memLp w).integrable one_le_two

lemma int_star {f : I → ℂ} (hf : Integrable f volume) :
    Integrable (fun x => star (f x)) volume :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

lemma setInt_Ici (q : L2I) (t : I) : ∫ x in Ici t, q x = primitive q 1 - primitive q t := by
  have h := integral_add_compl (measurableSet_Iio (a := t)) (L2_integrable q)
  rw [compl_Iio, int_eq_P1, setIntegral_congr_set Iio_ae_eq_Iic, ← P_eq_setIntegral] at h
  rw [← h]; ring

lemma ibp (p q : L2I) :
    ⟪J0 p, q⟫_ℂ + ⟪p, J0 q⟫_ℂ = star (primitive p 1) * primitive q 1 := by
  let F : I × I → ℂ := {z : I × I | z.2 ≤ z.1}.indicator (fun z => q z.1 * star (p z.2))
  have hF : Integrable F (volume.prod volume) := by
    have h1 : Integrable (fun z : I × I => q z.1 * star (p z.2)) (volume.prod volume) :=
      (L2_integrable q).mul_prod (int_star (L2_integrable p))
    exact h1.indicator (measurableSet_le measurable_snd measurable_fst)
  have e1 : ⟪J0 p, q⟫_ℂ = ∫ x, ∫ t, F (x, t) := by
    rw [inner_L2]
    refine integral_congr_ae ((J0_ae p).mono fun x hx => ?_)
    simp only
    rw [hx, P_eq_setIntegral, Complex.star_def, ← integral_conj, ← integral_mul_const,
      ← integral_indicator measurableSet_Iic]
    congr 1; ext t
    simp only [F, Set.indicator, mem_Iic, mem_ofPred_eq]
    split_ifs <;> simp [Complex.star_def, mul_comm]
  have e2 : ∫ x, ∫ t, F (x, t) = ∫ t, (primitive q 1 - primitive q t) * star (p t) := by
    rw [integral_integral_swap (f := fun x t => F (x, t)) hF]
    congr 1; ext t
    rw [← setInt_Ici, ← integral_mul_const, ← integral_indicator measurableSet_Ici]
    rfl
  have hb : Integrable (fun t => primitive q t * star (p t)) volume := by
    refine (int_star (L2_integrable p)).bdd_mul (c := ‖q‖) ((P_cont q).aestronglyMeasurable) ?_
    exact Eventually.of_forall (fun t => P_bound q t)
  have e3 : ∫ t, (primitive q 1 - primitive q t) * star (p t) =
      primitive q 1 * star (primitive p 1) - ⟪p, J0 q⟫_ℂ := by
    simp_rw [sub_mul]
    rw [integral_sub ((int_star (L2_integrable p)).const_mul _) hb, integral_const_mul,
      Complex.star_def, integral_conj, int_eq_P1, inner_L2]
    congr 1
    refine integral_congr_ae ((J0_ae q).mono fun x hx => ?_)
    simp only; rw [hx, mul_comm]; rfl
  rw [e1, e2, e3]; ring

end
end Q324651

namespace Q324651
open OMA.S_mo_324651
noncomputable section

def Jd : Dirichlet →L[ℂ] L2I := J0.comp Dirichlet.subtypeL

lemma Jd_apply (u : Dirichlet) : Jd u = J0 (u : L2I) := rfl

def Struct (a : I) (b lam : ℝ) (u : L2I) : Prop :=
  ∃ c1 c2 : ℂ, u + (lam : ℂ) • J0 (J0 u) = c1 • cut a + c2 • (cut 1 - cut a) ∧
    c2 - c1 = (b : ℂ) * primitive u a

lemma dir_P1 (v : Dirichlet) : primitive (v : L2I) 1 = 0 := by
  have h : innerSL ℂ (cut 1) (v : L2I) = 0 := v.2
  exact h

lemma mem_dir {v : L2I} (h : primitive v 1 = 0) : v ∈ Dirichlet := by
  show innerSL ℂ (cut 1) v = 0
  simpa [primitive] using h

lemma P_cut (s x : I) : primitive (cut s) x = ((min (x : ℝ) s : ℝ) : ℂ) := cut_inner x s

lemma ibp_dir (u v : L2I) (hv : primitive v 1 = 0) :
    ⟪J0 (J0 u), v⟫_ℂ = -⟪J0 u, J0 v⟫_ℂ := by
  have := ibp (J0 u) v
  rw [hv, mul_zero] at this
  linear_combination this

lemma inner_struct (a : I) (u : L2I) (c1 c2 : ℂ) (lam : ℝ)
    (hu : u + (lam : ℂ) • J0 (J0 u) = c1 • cut a + c2 • (cut 1 - cut a))
    (v : L2I) (hv : primitive v 1 = 0) :
    ⟪u, v⟫_ℂ = ((starRingEnd ℂ) c1 - (starRingEnd ℂ) c2) * primitive v a +
      (lam : ℂ) * ⟪J0 u, J0 v⟫_ℂ := by
  have h1 : ⟪u, v⟫_ℂ = ⟪u + (lam : ℂ) • J0 (J0 u), v⟫_ℂ - (lam : ℂ) * ⟪J0 (J0 u), v⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal]; ring
  rw [h1, hu, ibp_dir u v hv, inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left]
  have e1 : ⟪cut 1, v⟫_ℂ = 0 := hv
  have e2 : ⟪cut a, v⟫_ℂ = primitive v a := rfl
  rw [e1, e2]; ring

lemma form_iff_struct (a : I) (b lam : ℝ) (ha : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    (u : Dirichlet) : formEquation a b Jd lam u ↔ Struct a b lam u := by
  constructor
  · intro hf
    set w : L2I := (u : L2I) + (lam : ℂ) • J0 (J0 (u : L2I)) with hw
    let K : Submodule ℂ L2I := Submodule.span ℂ {cut a, cut 1}
    have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    have hperp : ∀ v ∈ Kᗮ, ⟪v, w⟫_ℂ = 0 := by
      intro v hv
      rw [Submodule.mem_orthogonal] at hv
      have hv1 : ⟪cut 1, v⟫_ℂ = 0 := hv _ (Submodule.subset_span (by simp))
      have hva : ⟪cut a, v⟫_ℂ = 0 := hv _ (Submodule.subset_span (by simp))
      have hfv := hf ⟨v, mem_dir hv1⟩
      simp only [Jd_apply] at hfv
      have e : primitive v a = 0 := hva
      rw [show primitive ((⟨v, mem_dir hv1⟩ : Dirichlet) : L2I) a = 0 from e, mul_zero,
        mul_zero, add_zero] at hfv
      rw [inner_eq_zero_symm, hw, inner_add_left, inner_smul_left, Complex.conj_ofReal,
        ibp_dir _ v hv1]
      rw [hfv]; ring
    have hwK : w ∈ K := by
      rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
      intro v hv
      exact hperp v hv
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hwK
    refine ⟨α + β, β, ?_, ?_⟩
    · rw [← hw, ← hαβ]; module
    · have hu' : (u : L2I) + (lam : ℂ) • J0 (J0 (u : L2I)) =
          (α + β) • cut a + β • (cut 1 - cut a) := by
        rw [← hw, ← hαβ]; module
      set v0 : L2I := cut a - ((a : ℝ) : ℂ) • cut 1 with hv0
      have hv01 : primitive v0 1 = 0 := by
        simp only [hv0, primitive, inner_sub_right, inner_smul_right]
        rw [cut_inner, cut_inner]
        simp [min_eq_right a.2.2]
      have hv0a : primitive v0 a = ((a : ℝ) : ℂ) * (1 - (a : ℝ)) := by
        simp only [hv0, primitive, inner_sub_right, inner_smul_right]
        rw [cut_inner, cut_inner]
        simp [min_eq_left a.2.2]; ring
      have hne : primitive v0 a ≠ 0 := by
        rw [hv0a]
        have : ((a : ℝ) : ℂ) * (1 - (a : ℝ)) = (((a : ℝ) * (1 - a) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_ne_zero]
        exact (mul_pos ha (by linarith)).ne'
      have hfv := hf ⟨v0, mem_dir hv01⟩
      simp only [Jd_apply] at hfv
      rw [inner_struct a _ _ _ lam hu' v0 hv01] at hfv
      have key : ((starRingEnd ℂ) (α + β) - (starRingEnd ℂ) β +
          (b : ℂ) * star (primitive (u : L2I) a)) * primitive v0 a = 0 := by
        linear_combination hfv
      have key2 := (mul_eq_zero.1 key).resolve_right hne
      have key3 := congrArg (starRingEnd ℂ) key2
      simp only [map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_zero,
        Complex.star_def] at key3
      linear_combination -key3
  · rintro ⟨c1, c2, hu, hj⟩ v
    simp only [Jd_apply]
    rw [inner_struct a _ c1 c2 lam hu (v : L2I) (dir_P1 v)]
    have hj' := congrArg (starRingEnd ℂ) hj
    simp only [map_sub, map_mul, Complex.conj_ofReal] at hj'
    rw [Complex.star_def]
    linear_combination (-(primitive (v : L2I) a)) * hj'

end
end Q324651

namespace Q324651
open OMA.S_mo_324651
noncomputable section

def Psi (f : I → ℂ) (y : ℝ) : ℂ := ∫ t in (0 : ℝ)..y, extend f t

def IPsi (f : I → ℂ) (y : ℝ) : ℂ := ∫ t in (0 : ℝ)..y, Psi f t

lemma ext_cont {f : I → ℂ} (hf : Continuous f) : Continuous (extend f) :=
  hf.Icc_extend'

lemma Psi_deriv {f : I → ℂ} (hf : Continuous f) (y : ℝ) :
    HasDerivAt (Psi f) (extend f y) y :=
  ((ext_cont hf).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma Psi_cont {f : I → ℂ} (hf : Continuous f) : Continuous (Psi f) :=
  continuous_iff_continuousAt.2 fun y => (Psi_deriv hf y).continuousAt

lemma IPsi_deriv {f : I → ℂ} (hf : Continuous f) (y : ℝ) :
    HasDerivAt (IPsi f) (Psi f y) y :=
  ((Psi_cont hf).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma IPsi_cont {f : I → ℂ} (hf : Continuous f) : Continuous (IPsi f) :=
  continuous_iff_continuousAt.2 fun y => (IPsi_deriv hf y).continuousAt

lemma extend_val (f : I → ℂ) (x : I) : extend f x = f x := by
  simp [OMA.S_mo_324651.extend]

lemma extend_mem (f : I → ℂ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : extend f y = f ⟨y, hy⟩ :=
  IccExtend_of_mem _ _ hy

lemma L_int (w : L2I) (φ : I → ℂ) (h : (w : I → ℂ) =ᵐ[volume] φ) (x : I) :
    primitive w x = ∫ t in (0 : ℝ)..(x : ℝ), extend φ t := by
  rw [P_eq_setIntegral, setIntegral_congr_ae measurableSet_Iic (h.mono fun t ht _ => ht),
    ← integral_indicator measurableSet_Iic]
  have e : ∀ t : I, (Iic x).indicator φ t = (Iic (x : ℝ)).indicator (extend φ) (t : ℝ) := by
    intro t
    simp only [Set.indicator, mem_Iic, Subtype.coe_le_coe]
    split_ifs <;> simp [extend_val]
  simp_rw [e]
  have hs : Icc (0 : ℝ) 1 ∩ Iic (x : ℝ) = Icc 0 (x : ℝ) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans x.2.2⟩, h3⟩
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc,
    setIntegral_indicator measurableSet_Iic, hs, intervalIntegral.integral_of_le x.2.1,
    ← integral_Icc_eq_integral_Ioc]

lemma PJ0 (w : L2I) (φ : I → ℂ) (h : (w : I → ℂ) =ᵐ[volume] φ) (x : I) :
    primitive (J0 w) x = IPsi φ x := by
  rw [L_int (J0 w) (primitive w) (J0_ae w) x, IPsi]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le x.2.1] at ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.2.2⟩
  rw [extend_mem _ ht', L_int w φ h, Psi]

def Fm (a : I) (c1 c2 : ℂ) (lam : ℝ) (f : I → ℂ) (x : ℝ) : ℂ :=
  c1 * ((min x a : ℝ) : ℂ) + c2 * ((x : ℂ) - ((min x a : ℝ) : ℂ)) - (lam : ℂ) * IPsi f x

lemma struct_formula (a : I) (lam : ℝ) (u : L2I) (c1 c2 : ℂ)
    (hu : u + (lam : ℂ) • J0 (J0 u) = c1 • cut a + c2 • (cut 1 - cut a)) (x : I) :
    primitive u x = Fm a c1 c2 lam (primitive u) x := by
  have h := congrArg (fun w => primitive w x) hu
  have h2 : primitive (J0 (J0 u)) x = IPsi (primitive u) x := PJ0 _ _ (J0_ae u) x
  simp only [primitive, inner_add_right, inner_smul_right, inner_sub_right] at h h2
  rw [h2, cut_inner, cut_inner] at h
  simp only [Set.Icc.coe_one, min_eq_left x.2.2] at h
  rw [Fm]
  simp only [primitive]
  linear_combination h

lemma side_A {p q : ℝ} (lam : ℝ) (E G D : ℝ → ℂ) (hEG : ∀ y ∈ Ioo p q, E y = G y)
    (hG : ∀ y, HasDerivAt G (D y) y) (hD : ∀ y, HasDerivAt D (-(lam : ℂ) * E y) y) :
    ∀ x ∈ Ioo p q, DifferentiableAt ℝ E x ∧ HasDerivAt (deriv E) (-(lam : ℂ) * E x) x := by
  have hE : ∀ y ∈ Ioo p q, HasDerivAt E (D y) y := by
    intro y hy
    refine (hG y).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using hEG z hz
  intro x hx
  refine ⟨(hE x hx).differentiableAt, (hD x).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using (hE z hz).deriv

lemma interface_of_struct (a : I) (b lam : ℝ) (ha : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    (u : L2I) (hu1 : primitive u 1 = 0) (hS : Struct a b lam u) :
    interfaceEquation a b lam (primitive u) := by
  obtain ⟨c1, c2, hu, hj⟩ := hS
  set f := primitive u with hfdef
  have hfc : Continuous f := P_cont u
  have hE : ∀ y (hy : y ∈ Icc (0 : ℝ) 1), extend f y = Fm a c1 c2 lam f y := by
    intro y hy
    rw [extend_mem _ hy]
    exact struct_formula a lam u c1 c2 hu ⟨y, hy⟩
  let G1 : ℝ → ℂ := fun y => c1 * (y : ℂ) - (lam : ℂ) * IPsi f y
  let G2 : ℝ → ℂ := fun y => c1 * ((a : ℝ) : ℂ) + c2 * ((y : ℂ) - ((a : ℝ) : ℂ)) -
    (lam : ℂ) * IPsi f y
  have hF1 : ∀ y (hy : y ∈ Icc (0 : ℝ) 1), y ≤ a → extend f y = G1 y := by
    intro y hy hya
    rw [hE y hy, Fm, min_eq_left hya]; simp only [G1]; ring
  have hF2 : ∀ y (hy : y ∈ Icc (0 : ℝ) 1), (a : ℝ) ≤ y → extend f y = G2 y := by
    intro y hy hya
    rw [hE y hy, Fm, min_eq_right hya]
  have hG1 : ∀ y, HasDerivAt G1 (c1 - (lam : ℂ) * Psi f y) y := by
    intro y
    have := ((hasDerivAt_id y).ofReal_comp.const_mul c1).sub ((IPsi_deriv hfc y).const_mul (lam : ℂ))
    refine this.congr_deriv ?_; simp
  have hG2 : ∀ y, HasDerivAt G2 (c2 - (lam : ℂ) * Psi f y) y := by
    intro y
    have := (((hasDerivAt_id y).ofReal_comp.sub_const ((a : ℝ) : ℂ)).const_mul c2).const_add
      (c1 * ((a : ℝ) : ℂ)) |>.sub ((IPsi_deriv hfc y).const_mul (lam : ℂ))
    refine this.congr_deriv ?_; simp
  have hD : ∀ c : ℂ, ∀ y, HasDerivAt (fun y => c - (lam : ℂ) * Psi f y)
      (-(lam : ℂ) * extend f y) y := by
    intro c y
    have := ((Psi_deriv hfc y).const_mul (lam : ℂ)).const_sub c
    refine this.congr_deriv ?_; ring
  refine ⟨hfc, ?_, hu1, ?_, ?_⟩
  · have := hE 0 ⟨le_rfl, zero_le_one⟩
    rw [extend_mem f ⟨le_rfl, zero_le_one⟩] at this
    rw [show (0 : I) = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ from rfl, this, Fm, IPsi]
    simp [min_eq_left ha.le]
  · intro x hx
    rcases hx with hx | hx
    · exact side_A lam (extend f) G1 _ (fun y hy => hF1 y ⟨hy.1.le, by linarith [hy.2]⟩ hy.2.le)
        hG1 (hD c1) x hx
    · exact side_A lam (extend f) G2 _ (fun y hy => hF2 y ⟨by linarith [hy.1, a.2.1], hy.2.le⟩ hy.1.le)
        hG2 (hD c2) x hx
  · refine ⟨c1 - (lam : ℂ) * Psi f a, c2 - (lam : ℂ) * Psi f a, ?_, ?_, ?_⟩
    · refine (hG1 a).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (hF1 a ⟨a.2.1, a.2.2⟩ le_rfl)
      filter_upwards [inter_mem_nhdsWithin (Iic (a : ℝ)) (Ioi_mem_nhds ha)] with y hy
      exact hF1 y ⟨hy.2.le, hy.1.trans a.2.2⟩ hy.1
    · refine (hG2 a).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (hF2 a ⟨a.2.1, a.2.2⟩ le_rfl)
      filter_upwards [inter_mem_nhdsWithin (Ici (a : ℝ)) (Iio_mem_nhds ha1)] with y hy
      exact hF2 y ⟨a.2.1.trans hy.1, hy.2.le⟩ hy.1
    · rw [← hj]; ring

end
end Q324651

namespace Q324651
open OMA.S_mo_324651
noncomputable section

lemma const_Ioo {p q : ℝ} {g : ℝ → ℂ} (hd : ∀ y ∈ Ioo p q, HasDerivAt g 0 y)
    {y z : ℝ} (hy : y ∈ Ioo p q) (hz : z ∈ Ioo p q) : g y = g z :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hy hz

lemma const_Icc {p q : ℝ} (hpq : p < q) {g : ℝ → ℂ} (hc : ContinuousOn g (Icc p q))
    (hd : ∀ y ∈ Ioo p q, HasDerivAt g 0 y) : ∀ y ∈ Icc p q, g y = g p := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hconst : EqOn g (fun _ => g ((p + q) / 2)) (Ioo p q) :=
    fun y hy => const_Ioo hd hy hm
  have heq : EqOn g (fun _ => g ((p + q) / 2)) (Icc p q) :=
    hconst.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hpq.ne])
  intro y hy
  rw [heq hy, heq (left_mem_Icc.2 hpq.le)]

lemma side_B {p q : ℝ} (hpq : p < q) (E : ℝ → ℂ) (hEc : Continuous E) (lam : ℝ)
    (Ps IPs : ℝ → ℂ) (hPs : ∀ y, HasDerivAt Ps (E y) y) (hIPs : ∀ y, HasDerivAt IPs (Ps y) y)
    (hode : ∀ x ∈ Ioo p q, DifferentiableAt ℝ E x ∧ HasDerivAt (deriv E) (-(lam : ℂ) * E x) x) :
    ∃ K : ℂ, ∀ y ∈ Icc p q, E y = E p + K * ((y : ℂ) - p) - (lam : ℂ) * (IPs y - IPs p) := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hg : ∀ y ∈ Ioo p q, HasDerivAt (fun y => deriv E y + (lam : ℂ) * Ps y) 0 y := by
    intro y hy
    have := (hode y hy).2.add ((hPs y).const_mul (lam : ℂ))
    refine this.congr_deriv ?_; ring
  set K := deriv E ((p + q) / 2) + (lam : ℂ) * Ps ((p + q) / 2) with hK
  have hDE : ∀ y ∈ Ioo p q, deriv E y = K - (lam : ℂ) * Ps y := by
    intro y hy
    have := const_Ioo hg hy hm
    rw [hK, ← this]; ring
  refine ⟨K, ?_⟩
  let h : ℝ → ℂ := fun y => E y - (E p + K * ((y : ℂ) - p) - (lam : ℂ) * (IPs y - IPs p))
  have hIPc : Continuous IPs := continuous_iff_continuousAt.2 fun y => (hIPs y).continuousAt
  have hc : ContinuousOn h (Icc p q) := by
    apply Continuous.continuousOn
    fun_prop
  have hd : ∀ y ∈ Ioo p q, HasDerivAt h 0 y := by
    intro y hy
    have h1 : HasDerivAt E (K - (lam : ℂ) * Ps y) y := by
      rw [← hDE y hy]; exact (hode y hy).1.hasDerivAt
    have h2 := ((((hasDerivAt_id y).ofReal_comp.sub_const (p : ℂ)).const_mul K).const_add (E p)).sub
      (((hIPs y).sub_const (IPs p)).const_mul (lam : ℂ))
    have := h1.sub h2
    refine this.congr_deriv ?_; simp
  intro y hy
  have := const_Icc hpq hc hd y hy
  simp only [h, sub_self, mul_zero, add_zero] at this
  linear_combination this

lemma struct_of_interface (a : I) (b lam : ℝ) (ha : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    (f : I → ℂ) (hf : interfaceEquation a b lam f) :
    ∃ u : L2I, primitive u = f ∧ Struct a b lam u := by
  obtain ⟨hfc, hf0, hf1, hode, dl, dr, hdl, hdr, hjump⟩ := hf
  set E := extend f with hEdef
  have hEc : Continuous E := ext_cont hfc
  obtain ⟨K1, hK1⟩ := side_B ha E hEc lam (Psi f) (IPsi f) (Psi_deriv hfc) (IPsi_deriv hfc)
    (fun x hx => hode x (Or.inl hx))
  obtain ⟨K2, hK2⟩ := side_B ha1 E hEc lam (Psi f) (IPsi f) (Psi_deriv hfc) (IPsi_deriv hfc)
    (fun x hx => hode x (Or.inr hx))
  have hE0 : E 0 = 0 := by
    rw [hEdef, extend_mem f ⟨le_rfl, zero_le_one⟩]; exact hf0
  have hIP0 : IPsi f 0 = 0 := by simp [IPsi]
  have hL : ∀ y ∈ Icc (0 : ℝ) a, E y = K1 * (y : ℂ) - (lam : ℂ) * IPsi f y := by
    intro y hy
    rw [hK1 y hy, hE0, hIP0]; push_cast; ring
  have hR : ∀ y ∈ Icc (a : ℝ) 1, E y = K1 * ((a : ℝ) : ℂ) + K2 * ((y : ℂ) - (a : ℝ)) -
      (lam : ℂ) * IPsi f y := by
    intro y hy
    rw [hK2 y hy, hL a ⟨ha.le, le_rfl⟩]; ring
  -- derivatives at a
  have hG1 : HasDerivAt (fun y : ℝ => K1 * (y : ℂ) - (lam : ℂ) * IPsi f y)
      (K1 - (lam : ℂ) * Psi f a) a := by
    have := ((hasDerivAt_id (a : ℝ)).ofReal_comp.const_mul K1).sub
      ((IPsi_deriv hfc a).const_mul (lam : ℂ))
    refine this.congr_deriv ?_; simp
  have hG2 : HasDerivAt (fun y : ℝ => K1 * ((a : ℝ) : ℂ) + K2 * ((y : ℂ) - (a : ℝ)) -
      (lam : ℂ) * IPsi f y) (K2 - (lam : ℂ) * Psi f a) a := by
    have := (((hasDerivAt_id (a : ℝ)).ofReal_comp.sub_const ((a : ℝ) : ℂ)).const_mul K2).const_add
      (K1 * ((a : ℝ) : ℂ)) |>.sub ((IPsi_deriv hfc a).const_mul (lam : ℂ))
    refine this.congr_deriv ?_; simp
  have hdl' : dl = K1 - (lam : ℂ) * Psi f a :=
    ((uniqueDiffOn_Icc ha) a ⟨ha.le, le_rfl⟩).eq_deriv _ (hdl.mono Icc_subset_Iic_self)
      (hG1.hasDerivWithinAt.congr (fun y hy => hL y hy) (hL a ⟨ha.le, le_rfl⟩))
  have hdr' : dr = K2 - (lam : ℂ) * Psi f a :=
    ((uniqueDiffOn_Icc ha1) a ⟨le_rfl, ha1.le⟩).eq_deriv _ (hdr.mono Icc_subset_Ici_self)
      (hG2.hasDerivWithinAt.congr (fun y hy => hR y hy) (hR a ⟨le_rfl, ha1.le⟩))
  -- the L2 element
  let bf : I →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨f, hfc⟩
  let wf : L2I := BoundedContinuousFunction.toLp 2 volume ℂ bf
  have hwf : (wf : I → ℂ) =ᵐ[volume] f := BoundedContinuousFunction.coeFn_toLp _ _ _ _
  let u : L2I := K1 • cut a + K2 • (cut 1 - cut a) - (lam : ℂ) • J0 wf
  have hPu : primitive u = f := by
    funext x
    have h2 : primitive (J0 wf) x = IPsi f x := PJ0 wf f hwf x
    simp only [u, primitive, inner_add_right, inner_smul_right, inner_sub_right] at h2 ⊢
    rw [h2, cut_inner, cut_inner]
    simp only [Set.Icc.coe_one, min_eq_left x.2.2]
    rw [← extend_val f x, ← hEdef]
    rcases le_total (x : ℝ) a with hxa | hxa
    · rw [min_eq_left hxa, hL x ⟨x.2.1, hxa⟩]; ring
    · rw [min_eq_right hxa, hR x ⟨hxa, x.2.2⟩]
  have hJu : J0 u = wf := by
    show BoundedContinuousFunction.toLp 2 volume ℂ (PC u) = wf
    congr 1
    ext x
    rw [PC_apply, hPu]; rfl
  refine ⟨u, hPu, K1, K2, ?_, ?_⟩
  · rw [hJu]; simp only [u]; abel
  · rw [hPu, ← hjump, hdl', hdr']; ring

end
end Q324651

namespace Q324651
open OMA.S_mo_324651
noncomputable section

instance dirComplete : CompleteSpace Dirichlet :=
  (ContinuousLinearMap.isClosed_ker (innerSL ℂ (cut 1))).completeSpace_coe

lemma Jd_compact : IsCompactOperator Jd := J0_compact.comp_clm _

lemma Jd_inj {u : Dirichlet} (h : Jd u = 0) : u = 0 :=
  Subtype.ext (P_inj (J0_inj h))

def ev (a : I) : Dirichlet →L[ℂ] ℂ := (innerSL ℂ (cut a)).comp Dirichlet.subtypeL

lemma ev_apply (a : I) (u : Dirichlet) : ev a u = primitive (u : L2I) a := rfl

def evA (a : I) : ℂ →L[ℂ] Dirichlet := ContinuousLinearMap.adjoint (ev a)

def Rop (a : I) : Dirichlet →L[ℂ] Dirichlet := (evA a).comp (ev a)

def rr (a : I) : ℝ := ‖evA a 1‖ ^ 2

lemma inner_C (z w : ℂ) : ⟪z, w⟫_ℂ = star z * w := by
  simp [mul_comm]

lemma inner_R_left (a : I) (x y : Dirichlet) : ⟪Rop a x, y⟫_ℂ = star (ev a x) * ev a y := by
  simp only [Rop, ContinuousLinearMap.comp_apply, evA, ContinuousLinearMap.adjoint_inner_left]
  exact inner_C _ _

lemma inner_R_right (a : I) (x y : Dirichlet) : ⟪x, Rop a y⟫_ℂ = star (ev a x) * ev a y := by
  simp only [Rop, ContinuousLinearMap.comp_apply, evA, ContinuousLinearMap.adjoint_inner_right]
  exact inner_C _ _

lemma ev_evA (a : I) (z : ℂ) : ev a (evA a z) = z * (rr a : ℂ) := by
  have h1 : ev a (evA a z) = ⟪(1 : ℂ), ev a (evA a z)⟫_ℂ := by rw [inner_C]; simp
  have h2 : evA a z = z • evA a 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h1, evA, ← ContinuousLinearMap.adjoint_inner_left, ← evA, h2, inner_smul_right,
    inner_self_eq_norm_sq_to_K, rr]
  norm_cast

lemma RR (a : I) (x : Dirichlet) : Rop a (Rop a x) = (rr a : ℂ) • Rop a x := by
  simp only [Rop, ContinuousLinearMap.comp_apply]
  rw [ev_evA, mul_comm, ← smul_eq_mul, map_smul]

def cc (b r : ℝ) : ℝ := -b / (Real.sqrt (1 + b * r) * (1 + Real.sqrt (1 + b * r)))

lemma cc_id (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    b + 2 * cc b r + 2 * b * cc b r * r + cc b r ^ 2 * r + b * cc b r ^ 2 * r ^ 2 = 0 := by
  set s := Real.sqrt (1 + b * r) with hs
  have hs2 : s ^ 2 = 1 + b * r := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hcr : 1 + cc b r * r = 1 / s := by
    rw [cc, ← hs]
    field_simp
    linear_combination hs2
  have hc : cc b r * (1 + s) * s = -b := by
    rw [cc, ← hs]; field_simp
  have : b + 2 * cc b r + 2 * b * cc b r * r + cc b r ^ 2 * r + b * cc b r ^ 2 * r ^ 2 =
      b * (1 + cc b r * r) ^ 2 + cc b r * (1 + (1 + cc b r * r)) := by ring
  rw [this, hcr]
  field_simp
  linear_combination hc

def Sop (a : I) (b : ℝ) : Dirichlet →L[ℂ] Dirichlet := 1 + ((cc b (rr a) : ℝ) : ℂ) • Rop a

def Aop (a : I) (b : ℝ) : Dirichlet →L[ℂ] Dirichlet := 1 + ((b : ℝ) : ℂ) • Rop a

lemma SAS (a : I) (b : ℝ) (hb : 0 ≤ b) (x : Dirichlet) : Sop a b (Aop a b (Sop a b x)) = x := by
  have hc := cc_id b (rr a) hb (by unfold rr; positivity)
  set c := cc b (rr a)
  simp only [Sop, Aop, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, map_add, map_smul, RR]
  have hc' : ((b : ℂ) + 2 * (c : ℂ) + 2 * (b : ℂ) * c * (rr a) + (c : ℂ) ^ 2 * (rr a) +
      (b : ℂ) * (c : ℂ) ^ 2 * (rr a) ^ 2) = 0 := by exact_mod_cast hc
  linear_combination (norm := module) hc' • Rop a x

end
end Q324651

namespace Q324651
open OMA.S_mo_324651
noncomputable section

lemma Sop_symm (a : I) (b : ℝ) (x y : Dirichlet) :
    ⟪Sop a b x, y⟫_ℂ = ⟪x, Sop a b y⟫_ℂ := by
  simp only [Sop, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, inner_R_left, inner_R_right]

lemma Aop_inner (a : I) (b : ℝ) (u v : Dirichlet) :
    ⟪Aop a b u, v⟫_ℂ = ⟪(u : L2I), (v : L2I)⟫_ℂ +
      (b : ℂ) * (star (primitive (u : L2I) a) * primitive (v : L2I) a) := by
  simp only [Aop, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    inner_R_left, ev_apply]
  rfl

def Kop : Dirichlet →L[ℂ] Dirichlet := (ContinuousLinearMap.adjoint Jd).comp Jd

lemma Kop_left (x y : Dirichlet) : ⟪Kop x, y⟫_ℂ = ⟪Jd x, Jd y⟫_ℂ := by
  simp only [Kop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

lemma Kop_right (x y : Dirichlet) : ⟪x, Kop y⟫_ℂ = ⟪Jd x, Jd y⟫_ℂ := by
  simp only [Kop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

def Top (a : I) (b : ℝ) : Dirichlet →L[ℂ] Dirichlet := (Sop a b).comp (Kop.comp (Sop a b))

lemma Top_symm (a : I) (b : ℝ) : (Top a b : Dirichlet →ₗ[ℂ] Dirichlet).IsSymmetric := by
  intro x y
  simp only [Top, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [Sop_symm, ← Sop_symm a b x, Kop_left, ← Kop_right, Sop_symm]

lemma Top_compact (a : I) (b : ℝ) : IsCompactOperator (Top a b) :=
  ((Jd_compact.clm_comp (ContinuousLinearMap.adjoint Jd)).comp_clm (Sop a b)).clm_comp (Sop a b)

lemma Sop_inj (a : I) (b : ℝ) (hb : 0 ≤ b) {x : Dirichlet} (h : Sop a b x = 0) : x = 0 := by
  rw [← SAS a b hb x, h, map_zero, map_zero]

lemma eigen_mode (a : I) (b : ℝ) (hb : 0 < b) (μ : ℂ) (w : Dirichlet)
    (hw : w ∈ Module.End.eigenspace (Top a b : Module.End ℂ Dirichlet) μ)
    (hne : Sop a b w ≠ 0) : Sop a b w ∈ formModes a b Jd := by
  rw [Module.End.mem_eigenspace_iff] at hw
  set u := Sop a b w with hu
  have hw' : Sop a b (Aop a b u) = w := SAS a b hb.le w
  have hK : Kop u = μ • Aop a b u := by
    rw [← sub_eq_zero]
    apply Sop_inj a b hb.le
    have h1 : Sop a b (Kop u) = μ • w := hw
    rw [map_sub, map_smul, hw', h1, sub_self]
  have hJ : Jd u ≠ 0 := fun h => hne (Jd_inj h)
  set Q : ℝ := ‖(u : L2I)‖ ^ 2 + b * ‖primitive (u : L2I) a‖ ^ 2 with hQ
  have hQpos : 0 < Q := by
    have : 0 < ‖(u : L2I)‖ := by
      rw [norm_pos_iff]; intro h; exact hne (Subtype.ext h)
    positivity
  have hAQ : ⟪Aop a b u, u⟫_ℂ = (Q : ℂ) := by
    rw [Aop_inner, inner_self_eq_norm_sq_to_K, Complex.star_def, Complex.conj_mul', hQ]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  have hcm : (starRingEnd ℂ) μ * (Q : ℂ) = ((‖Jd u‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := Kop_left u u
    rw [hK, inner_smul_left, hAQ, inner_self_eq_norm_sq_to_K] at h1
    rw [h1]; simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
  have hJpos : 0 < ‖Jd u‖ := norm_pos_iff.2 hJ
  have hμ : (starRingEnd ℂ) μ = ((‖Jd u‖ ^ 2 / Q : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hQpos.ne')]
    exact hcm
  refine ⟨hne, Q / ‖Jd u‖ ^ 2, fun v => ?_⟩
  rw [← Aop_inner, ← Kop_left, hK, inner_smul_left, hμ]
  push_cast
  have : (Q : ℂ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have : ((‖Jd u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hJpos.ne'
  field_simp

lemma modes_dense (a : I) (b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ (formModes a b Jd)).topologicalClosure = ⊤ := by
  set V := ⨆ μ, Module.End.eigenspace (Top a b : Module.End ℂ Dirichlet) μ
  have hV : V.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (Top_compact a b)
      (Top_symm a b)
  have hmap : V.map (Sop a b : Dirichlet →ₗ[ℂ] Dirichlet) ≤
      Submodule.span ℂ (formModes a b Jd) := by
    rw [Submodule.map_iSup]
    refine iSup_le fun μ => ?_
    rintro _ ⟨w, hw, rfl⟩
    by_cases h : Sop a b w = 0
    · rw [ContinuousLinearMap.coe_coe, h]; exact zero_mem _
    · exact Submodule.subset_span (eigen_mode a b hb μ w hw h)
  have hsurj : V.topologicalClosure.map (Sop a b : Dirichlet →ₗ[ℂ] Dirichlet) = ⊤ := by
    rw [hV, Submodule.map_top, LinearMap.range_eq_top]
    intro x
    exact ⟨Aop a b (Sop a b x), SAS a b hb.le x⟩
  rw [eq_top_iff, ← hsurj]
  exact (Submodule.topologicalClosure_map (Sop a b) V).trans
    (Submodule.topologicalClosure_mono hmap)

lemma cut_zero : cut 0 = 0 := by
  have h := norm_cut_sq 0
  simp only [Set.Icc.coe_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

lemma range_dense :
    (LinearMap.range (Jd : Dirichlet →ₗ[ℂ] L2I)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro q hq
  rw [Submodule.mem_orthogonal] at hq
  have h1 : ∀ u : Dirichlet, ⟪(u : L2I), J0 q⟫_ℂ = 0 := by
    intro u
    have h0 : ⟪J0 (u : L2I), q⟫_ℂ = 0 := hq (Jd u) ⟨u, rfl⟩
    have h2 := ibp (u : L2I) q
    rw [h0, zero_add, dir_P1, star_zero, zero_mul] at h2
    exact h2
  set m := primitive (J0 q) 1 with hm
  set u0 : L2I := J0 q - m • cut 1 with hu0def
  have c11 : ⟪cut 1, cut 1⟫_ℂ = 1 := by rw [cut_inner]; simp
  have hu0 : primitive u0 1 = 0 := by
    simp only [hu0def, primitive, inner_sub_right, inner_smul_right, c11, mul_one]
    rw [hm, primitive, sub_self]
  have h3 : ⟪u0, J0 q⟫_ℂ = 0 := h1 ⟨u0, mem_dir hu0⟩
  have h4 : ⟪u0, cut 1⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have : ⟪cut 1, u0⟫_ℂ = 0 := hu0
    rw [this, map_zero]
  have h5 : ⟪u0, u0⟫_ℂ = 0 := by
    calc ⟪u0, u0⟫_ℂ = ⟪u0, J0 q - m • cut 1⟫_ℂ := rfl
      _ = 0 := by rw [inner_sub_right, inner_smul_right, h3, h4]; ring
  have hu00 : u0 = 0 := inner_self_eq_zero.1 h5
  have hJ : J0 q = m • cut 1 := sub_eq_zero.1 hu00
  have hae : primitive q =ᵐ[volume] fun _ => m := by
    have e1 := J0_ae q
    have e2 : ((m • cut 1 : L2I) : I → ℂ) =ᵐ[volume] fun _ => m := by
      have e3 : (cut 1 : I → ℂ) =ᵐ[volume] (Iic (1 : I)).indicator (fun _ => (1 : ℂ)) :=
        indicatorConstLp_coeFn
      filter_upwards [Lp.coeFn_smul m (cut 1), e3] with x hx hx3
      rw [hx, Pi.smul_apply, hx3, Iic_one_univ, indicator_univ, smul_eq_mul, mul_one]
    rw [hJ] at e1
    exact e1.symm.trans e2
  have hPq : primitive q = fun _ => m :=
    (Continuous.ae_eq_iff_eq volume (P_cont q) continuous_const).1 hae
  have hm0 : m = 0 := by
    have := congrFun hPq 0
    rw [← this, primitive, cut_zero, inner_zero_left]
  exact P_inj (fun x => by rw [hPq, hm0])

theorem final : Completeness := by
  intro a b ha ha1 hb
  have c2 : ∀ (lam : ℝ) (u : Dirichlet),
      formEquation a b Jd lam u ↔ interfaceEquation a b lam (primitive u) := by
    intro lam u
    rw [form_iff_struct a b lam ha ha1 u]
    constructor
    · exact interface_of_struct a b lam ha ha1 u (dir_P1 u)
    · intro hi
      obtain ⟨u', hu', hS⟩ := struct_of_interface a b lam ha ha1 _ hi
      have : u' - (u : L2I) = 0 := P_inj (fun x => by
        simp only [primitive, inner_sub_right]
        have := congrFun hu' x
        simp only [primitive] at this
        rw [this, sub_self])
      rw [← sub_eq_zero.1 this]; exact hS
  have c3 : ∀ (lam : ℝ) (f : I → ℂ), interfaceEquation a b lam f →
      ∃ u : Dirichlet, primitive u = f ∧ formEquation a b Jd lam u := by
    intro lam f hi
    obtain ⟨u', hu', hS⟩ := struct_of_interface a b lam ha ha1 f hi
    have hmem : u' ∈ Dirichlet := mem_dir (by rw [hu']; exact hi.2.2.1)
    exact ⟨⟨u', hmem⟩, hu', (form_iff_struct a b lam ha ha1 ⟨u', hmem⟩).2 hS⟩
  have hmodes : formModes a b Jd = interfaceModes a b := by
    ext u
    simp only [formModes, interfaceModes, mem_setOf_eq]
    constructor
    · rintro ⟨h0, lam, h⟩; exact ⟨h0, lam, (c2 lam u).1 h⟩
    · rintro ⟨h0, lam, h⟩; exact ⟨h0, lam, (c2 lam u).2 h⟩
  have hdense := modes_dense a b hb
  rw [hmodes] at hdense
  refine ⟨Jd, fun u => J0_ae u, c2, c3, ?_, ?_⟩
  · rw [eq_top_iff, ← range_dense]
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    rw [LinearMap.range_eq_map, ← hdense]
    refine (Submodule.topologicalClosure_map Jd _).trans (Submodule.topologicalClosure_mono ?_)
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨u, ⟨hu0, lam, hi⟩, rfl⟩
    refine ⟨primitive u, lam, ?_, hi, J0_ae u⟩
    intro h
    exact hu0 (Subtype.ext (P_inj (fun x => congrFun h x)))
  · intro u ε hε
    have hd : Dense (Submodule.span ℂ (interfaceModes a b) : Set Dirichlet) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 hdense
    have hC : 0 < ‖Jd‖ + 1 := by positivity
    obtain ⟨v, hv, hdist⟩ := hd.exists_dist_lt u (show 0 < ε / (‖Jd‖ + 1) by positivity)
    refine ⟨v, hv, ?_⟩
    rw [dist_eq_norm] at hdist
    have h1 : ‖Jd (u - v)‖ ≤ ‖Jd‖ * ‖u - v‖ := Jd.le_opNorm _
    rw [Real.sqrt_lt' hε]
    have hd0 : 0 ≤ ‖u - v‖ := norm_nonneg _
    have h2 : ‖u - v‖ * (‖Jd‖ + 1) < ε := by rwa [lt_div_iff₀ hC] at hdist
    have hA : ‖Jd (u - v)‖ ^ 2 ≤ (‖Jd‖ * ‖u - v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hB : (‖u - v‖ * (‖Jd‖ + 1)) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    nlinarith [mul_nonneg (norm_nonneg Jd) (mul_nonneg hd0 hd0)]

end
end Q324651

theorem OMA.solution : type_of% @OMA.S_mo_324651.main := Q324651.final
