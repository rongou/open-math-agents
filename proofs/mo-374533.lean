import OMAStatements.S_mo_374533
import Mathlib

-- Problem: mo-374533
-- Upstream: https://mathoverflow.net/questions/374533
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_374533
open MeasureTheory Set OMA.S_mo_374533
open scoped ContDiff

lemma cov (g : Space → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a) :
    ∫ p : Space, g (a * p.1, p.2) = a⁻¹ * ∫ p, g p := by
  have hm : Measurable (Prod.map (fun x : ℝ => a * x) (id : ℝ × ℝ → ℝ × ℝ)) :=
    (measurable_id.const_mul a).prodMap measurable_id
  have hmap : Measure.map (Prod.map (fun x : ℝ => a * x) (id : ℝ × ℝ → ℝ × ℝ))
      (volume : Measure Space) = ENNReal.ofReal a⁻¹ • (volume : Measure Space) := by
    have hma : Measurable (fun x : ℝ => a * x) := by fun_prop
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hma measurable_id, Real.map_volume_mul_left ha.ne', Measure.map_id, Measure.prod_smul_left,
      abs_of_pos (inv_pos.2 ha)]
  calc ∫ p : Space, g (a * p.1, p.2)
      = ∫ p : Space, g (Prod.map (fun x : ℝ => a * x) (id : ℝ × ℝ → ℝ × ℝ) p) := rfl
    _ = ∫ q, g q ∂(Measure.map (Prod.map (fun x : ℝ => a * x) (id : ℝ × ℝ → ℝ × ℝ))
      (volume : Measure Space)) := (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
    _ = a⁻¹ * ∫ p, g p := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 ha.le), smul_eq_mul]

lemma gs_cont (u : Space → ℝ) (hu : ContDiff ℝ ∞ u) : Continuous (gradientSq u) := by
  have hc := hu.continuous_fderiv (by simp)
  unfold gradientSq
  fun_prop

lemma gs_cs (u : Space → ℝ) (hu : HasCompactSupport u) : HasCompactSupport (gradientSq u) := by
  apply (hu.fderiv (𝕜 := ℝ)).mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  simp [gradientSq, hx]

lemma m6_cs (u : Space → ℝ) (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => |u x| ^ 6) := by
  apply hu.mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  simp [hx]

noncomputable def φ : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def A (a : ℝ) : Space →L[ℝ] Space :=
  (a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

lemma A_apply (a : ℝ) (p : Space) : A a p = (a * p.1, p.2) := rfl

noncomputable def U (a : ℝ) : Space → ℝ := fun p => φ (a * p.1, p.2)

lemma U_eq (a : ℝ) : U a = φ ∘ A a := rfl

lemma U_fderiv (a : ℝ) (p : Space) :
    fderiv ℝ (U a) p (1, 0, 0) = a * fderiv ℝ φ (a * p.1, p.2) (1, 0, 0) := by
  have hd : HasFDerivAt (U a) ((fderiv ℝ φ (A a p)).comp (A a)) p :=
    ((φ.contDiff (n := 1)).differentiable one_ne_zero (A a p)).hasFDerivAt.comp p (A a).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, A_apply, A_apply]
  have : ((a * (1 : ℝ), ((0 : ℝ), (0 : ℝ))) : Space) = a • ((1, 0, 0) : Space) := by
    ext <;> simp
  rw [this, map_smul, smul_eq_mul]


lemma exists_ne : ∃ q : Space, fderiv ℝ φ q (1, 0, 0) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (t • ((1, 0, 0) : Space))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => y • ((1, 0, 0) : Space)) ((1 : ℝ) • ((1, 0, 0) : Space)) t :=
      (hasDerivAt_id t).smul_const _
    have h2 := ((φ.contDiff (n := 1)).differentiable one_ne_zero
      (t • ((1, 0, 0) : Space))).hasFDerivAt.comp_hasDerivAt t h1
    rw [one_smul, h] at h2
    exact h2
  have hc := is_const_of_deriv_eq_zero (f := fun t : ℝ => φ (t • ((1, 0, 0) : Space)))
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 3
  have h0 : φ (0 : Space) = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have h3 : φ ((3 : ℝ) • ((1, 0, 0) : Space)) = 0 := by
    apply φ.zero_of_le_dist
    show (2 : ℝ) ≤ dist ((3 : ℝ) • ((1, 0, 0) : Space)) 0
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp
    norm_num
  simp only [zero_smul] at hc
  rw [h0, h3] at hc
  exact one_ne_zero hc

lemma g1_cont : Continuous (fun q : Space => (fderiv ℝ φ q (1, 0, 0)) ^ 2) := by
  have hc := (φ.contDiff (n := 1)).continuous_fderiv one_ne_zero
  fun_prop

lemma E1_pos : 0 < ∫ q : Space, (fderiv ℝ φ q (1, 0, 0)) ^ 2 := by
  obtain ⟨q, hq⟩ := exists_ne
  have hcs : HasCompactSupport (fun q : Space => (fderiv ℝ φ q (1, 0, 0)) ^ 2) := by
    apply (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [hx]
  exact g1_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs
    (fun q => sq_nonneg _) (pow_ne_zero 2 hq)

lemma U_test (a : ℝ) (ha : 1 ≤ a) : TestFunction (U a) := by
  have hsub : Function.support (U a) ⊆ Icc (-2 : ℝ) 2 ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := by
    intro p hp
    have hp' : (a * p.1, p.2) ∈ Metric.ball (0 : Space) φ.rOut := by
      rw [← φ.support_eq]; exact hp
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def] at hp'
    have h2 : φ.rOut = 2 := rfl
    rw [h2] at hp'
    simp only [Real.norm_eq_abs, max_lt_iff, abs_lt] at hp'
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ := hp'
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hK : IsClosed (Icc (-2 : ℝ) 2 ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)) :=
    isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have hts := closure_minimal hsub hK
  refine ⟨?_, ?_, ?_⟩
  · rw [U_eq]; exact φ.contDiff.comp (A a).contDiff
  · exact IsCompact.of_isClosed_subset (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (isClosed_tsupport _) hts
  · intro p hp
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ := hts hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end OMA.P_mo_374533

open OMA.P_mo_374533 in
theorem OMA.solution : type_of% @OMA.S_mo_374533.main := by
  intro C
  set E1 := ∫ q : OMA.S_mo_374533.Space, (fderiv ℝ φ q (1, 0, 0)) ^ 2 with hE1
  have hE1p : 0 < E1 := E1_pos
  set M := OMA.S_mo_374533.massSix φ with hM
  have hM0 : 0 ≤ M := MeasureTheory.integral_nonneg (fun _ => by positivity)
  set a := max 1 ((|C| * M + 1) / E1 ^ 3) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha2 : (|C| * M + 1) / E1 ^ 3 ≤ a := le_max_right _ _
  have ha0 : 0 < a := by linarith
  have hT := U_test a ha1
  have hgi : MeasureTheory.Integrable (OMA.S_mo_374533.gradientSq (U a)) :=
    (gs_cont _ hT.1).integrable_of_hasCompactSupport (gs_cs _ hT.2.1)
  have hmi : MeasureTheory.Integrable (fun x => |U a x| ^ 6) := by
    have hc : Continuous (U a) := hT.1.continuous
    exact (by fun_prop : Continuous (fun x => |U a x| ^ 6)).integrable_of_hasCompactSupport
      (m6_cs _ hT.2.1)
  refine ⟨U a, hT, hgi, hmi, ?_⟩
  have hmass : OMA.S_mo_374533.massSix (U a) = a⁻¹ * M := by
    have hc : Continuous (fun q : OMA.S_mo_374533.Space => |φ q| ^ 6) := by
      have := φ.continuous; fun_prop
    exact cov _ hc a ha0
  have hen : a * E1 ≤ OMA.S_mo_374533.energy (U a) := by
    have h1 : ∫ p : OMA.S_mo_374533.Space, (fderiv ℝ (U a) p (1, 0, 0)) ^ 2 = a * E1 := by
      simp_rw [U_fderiv, mul_pow]
      rw [MeasureTheory.integral_const_mul, cov _ g1_cont a ha0]
      rw [← hE1]
      field_simp
    rw [← h1]
    apply MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall
      (fun _ => sq_nonneg _)) hgi (Filter.Eventually.of_forall (fun p => ?_))
    simp only [OMA.S_mo_374533.gradientSq]
    nlinarith [sq_nonneg (fderiv ℝ (U a) p (0, 1, 0)), sq_nonneg (fderiv ℝ (U a) p (0, 0, 1))]
  rw [hmass]
  have hE13 : 0 < E1 ^ 3 := by positivity
  have hk : |C| * M + 1 ≤ a * E1 ^ 3 := by
    rw [div_le_iff₀ hE13] at ha2; linarith
  have hcube : (a * E1) ^ 3 ≤ OMA.S_mo_374533.energy (U a) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hen 3
  have ha3 : a * E1 ^ 3 ≤ (a * E1) ^ 3 := by
    have h2 : 1 ≤ a ^ 2 := by nlinarith
    have : a ≤ a ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    rw [mul_pow]; nlinarith
  have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hinv0 : 0 < a⁻¹ := inv_pos.2 ha0
  have hCM : C * (a⁻¹ * M) ≤ |C| * M := by
    have h1 : C * (a⁻¹ * M) ≤ |C| * (a⁻¹ * M) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : |C| * (a⁻¹ * M) ≤ |C| * M := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
      nlinarith
    linarith
  linarith
