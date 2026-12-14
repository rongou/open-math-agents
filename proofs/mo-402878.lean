import OMAStatements.S_mo_402878
import Mathlib

open MeasureTheory Set

namespace T402878

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def φ : E ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma φ_apply (x : E) : φ x = (x 0, x 1) := rfl

lemma hφ : MeasurePreserving φ :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

lemma vol_box (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume {y : E | y 0 ∈ s ∧ y 1 ∈ t} = volume s * volume t := by
  have : {y : E | y 0 ∈ s ∧ y 1 ∈ t} = φ ⁻¹' (s ×ˢ t) := rfl
  rw [this, hφ.measure_preimage (hs.prod ht).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]

lemma inv_top (δ : ℝ) (hδ : 0 < δ) :
    ∫⁻ a in Ioo 0 δ, ENNReal.ofReal (a⁻¹) = ⊤ := by
  by_contra h
  have hi : IntegrableOn (fun a : ℝ => a⁻¹) (Ioo 0 δ) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 h
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun a ha => inv_nonneg.2 ha.1.le)
  have : IntervalIntegrable (fun a : ℝ => a⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le]; exact hi
  rw [intervalIntegrable_inv_iff] at this
  rcases this with h1 | h1
  · exact hδ.ne h1
  · exact h1 (Set.left_mem_uIcc)

lemma div_top (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∫⁻ x in {x : E | x 0 ∈ Ioo 0 δ ∧ x 1 ∈ Ioo δ (2 * δ)}, ENNReal.ofReal (C * (x 0)⁻¹) = ⊤ := by
  have hset : {x : E | x 0 ∈ Ioo 0 δ ∧ x 1 ∈ Ioo δ (2 * δ)} = φ ⁻¹' (Ioo 0 δ ×ˢ Ioo δ (2 * δ)) := rfl
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (C * p.1⁻¹)) := by fun_prop
  have := hφ.setLIntegral_comp_preimage ((measurableSet_Ioo (a := (0:ℝ)) (b := δ)).prod (measurableSet_Ioo (a := δ) (b := 2 * δ))) hf
  rw [hset]
  simp only [φ_apply] at this
  rw [this, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ (by simp)]
  have h2 : ∫⁻ a in Ioo 0 δ, ENNReal.ofReal (C * a⁻¹) = ⊤ := by
    have : ∫⁻ a in Ioo 0 δ, ENNReal.ofReal (C * a⁻¹) = ENNReal.ofReal C * ∫⁻ a in Ioo 0 δ, ENNReal.ofReal (a⁻¹) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      congr 1; ext a; rw [ENNReal.ofReal_mul hC.le]
    rw [this, inv_top δ hδ, ENNReal.mul_top (by simpa using hC)]
  rw [h2, ENNReal.top_mul]
  simp; linarith


lemma norm_le_two (v : E) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]

lemma abs_le_norm0 (v : E) : |v 0| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v 0
  simpa [Real.norm_eq_abs] using this

end T402878

theorem sol402878 : ∃ (n r : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    IsOpen U ∧ Bornology.IsBounded U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U ∧ r ≤ n ∧
    (∀ x, Module.finrank ℝ (V x) = r) ∧ Measurable (fun x => (V x).starProjection) ∧
    ¬ ∃ U' : Set (EuclideanSpace ℝ (Fin n)), U' ⊆ U ∧ U' ∈ nhds 0 ∧
      ∃ X : Fin r → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        (∀ i, (MemLp (X i) 2 (volume.restrict U') ∧ (∫⁻ x in U', ∫⁻ y in U', ENNReal.ofReal (‖X i x - X i y‖ ^ 2 / ‖x - y‖ ^ (n + 1))) < ⊤)) ∧
        ∀ᵐ x ∂(volume.restrict U'),
          (∀ i j, inner ℝ (X i x) (X j x) = if i = j then (1 : ℝ) else 0) ∧
          Submodule.span ℝ (Set.range (fun i => X i x)) = V x := by
  classical
  let e0 : T402878.E := EuclideanSpace.single 0 1
  let e1 : T402878.E := EuclideanSpace.single 1 1
  let V : T402878.E → Submodule ℝ T402878.E := fun x => if 0 < x 0 then ℝ ∙ e0 else ℝ ∙ e1
  refine ⟨2, 1, Metric.ball 0 1, V, Metric.isOpen_ball, Metric.isBounded_ball,
    Metric.mem_ball_self one_pos, by norm_num, ?_, ?_, ?_⟩
  · intro x
    by_cases h : 0 < x 0
    · rw [show V x = ℝ ∙ e0 from if_pos h]
      exact finrank_span_singleton (K := ℝ) (v := e0) (by simp [e0])
    · rw [show V x = ℝ ∙ e1 from if_neg h]
      exact finrank_span_singleton (K := ℝ) (v := e1) (by simp [e1])
  · have hm : MeasurableSet {x : T402878.E | 0 < x 0} := measurableSet_lt measurable_const (by fun_prop)
    have : (fun x => (V x).starProjection) = fun x => if 0 < x 0 then (ℝ ∙ e0).starProjection
        else (ℝ ∙ e1).starProjection := by
      funext x; simp only [V]; split_ifs <;> rfl
    rw [this]; exact Measurable.ite hm measurable_const measurable_const
  · rintro ⟨U', hU'U, hU'0, X, hX, hae⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'0
    set Y := X 0 with hY
    have hP : ∀ᵐ x ∂(volume.restrict U'), |Y x 0| = if 0 < x 0 then 1 else 0 := by
      filter_upwards [hae] with x hx
      obtain ⟨h1, h2⟩ := hx
      have hn : inner ℝ (Y x) (Y x) = 1 := by simpa using h1 0 0
      have hmem : Y x ∈ V x := by rw [← h2]; exact Submodule.subset_span ⟨0, rfl⟩
      simp only [V] at hmem
      split_ifs at hmem ⊢ with hx0
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
        rw [← hc] at hn ⊢
        have h3 : ‖c • e0‖ = |c| := by simp [e0, norm_smul]
        rw [real_inner_self_eq_norm_sq, h3] at hn
        have h4 : (c • e0) 0 = c := by simp [e0]
        rw [h4]
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).1 hn
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
        rw [← hc]
        simp [e1]
    let F : T402878.E → T402878.E → ENNReal := fun x y =>
      if 0 < x 0 ∧ ¬ 0 < y 0 then ENNReal.ofReal (1 / ‖x - y‖ ^ (2 + 1)) else 0
    have hlow : (∫⁻ x in U', ∫⁻ y in U', F x y) ≤
        ∫⁻ x in U', ∫⁻ y in U', ENNReal.ofReal (‖Y x - Y y‖ ^ 2 / ‖x - y‖ ^ (2 + 1)) := by
      apply lintegral_mono_ae
      filter_upwards [hP] with x hx
      apply lintegral_mono_ae
      filter_upwards [hP] with y hy
      simp only [F]
      split_ifs with h
      · apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [if_pos h.1] at hx
        rw [if_neg h.2] at hy
        have hy0 : Y y 0 = 0 := abs_eq_zero.1 hy
        have h1 : 1 ≤ ‖Y x - Y y‖ := by
          have := T402878.abs_le_norm0 (Y x - Y y)
          simp only [PiLp.sub_apply, hy0, sub_zero] at this
          linarith
        nlinarith
      · exact zero_le
    set δ := ε / 4 with hδ
    have hδ0 : 0 < δ := by positivity
    let S : Set T402878.E := {x | x 0 ∈ Set.Ioo 0 δ ∧ x 1 ∈ Set.Ioo δ (2 * δ)}
    have hSm : MeasurableSet S := by
      apply MeasurableSet.inter
      · exact measurableSet_preimage (by fun_prop) measurableSet_Ioo
      · exact measurableSet_preimage (by fun_prop) measurableSet_Ioo
    have hSU : S ⊆ U' := by
      intro x hx
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      have := T402878.norm_le_two x
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hx
      rw [abs_of_pos a1, abs_of_pos (by linarith : (0:ℝ) < x 1)] at this
      linarith
    have hinner : ∀ x ∈ S, ENNReal.ofReal ((2 / 27) * (x 0)⁻¹) ≤ ∫⁻ y in U', F x y := by
      intro x hx
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hx
      set a := x 0 with ha
      let B : Set T402878.E := {y | y 0 ∈ Set.Ioc (-a) 0 ∧ y 1 ∈ Set.Ioo (x 1 - a) (x 1 + a)}
      have hBm : MeasurableSet B := by
        apply MeasurableSet.inter
        · exact measurableSet_preimage (by fun_prop) measurableSet_Ioc
        · exact measurableSet_preimage (by fun_prop) measurableSet_Ioo
      have hBU : B ⊆ U' := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, dist_zero_right]
        have := T402878.norm_le_two y
        obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hy
        rw [abs_of_nonpos c2, abs_of_pos (by linarith : (0:ℝ) < y 1)] at this
        linarith
      have hvol : volume B = ENNReal.ofReal a * ENNReal.ofReal (2 * a) := by
        rw [T402878.vol_box _ _ measurableSet_Ioc measurableSet_Ioo, Real.volume_Ioc, Real.volume_Ioo]
        congr 2 <;> ring
      calc ENNReal.ofReal ((2 / 27) * a⁻¹)
          = ENNReal.ofReal (1 / (3 * a) ^ (2 + 1)) * (ENNReal.ofReal a * ENNReal.ofReal (2 * a)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
            ring
        _ = ∫⁻ y in B, ENNReal.ofReal (1 / (3 * a) ^ (2 + 1)) := by
            rw [setLIntegral_const, hvol]
        _ ≤ ∫⁻ y in B, F x y := by
            apply setLIntegral_mono' hBm
            intro y hy
            obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hy
            simp only [F]
            rw [if_pos ⟨a1, not_lt.2 c2⟩]
            apply ENNReal.ofReal_le_ofReal
            have hpos : 0 < ‖x - y‖ := by
              have := T402878.abs_le_norm0 (x - y)
              simp only [PiLp.sub_apply] at this
              have : 0 < |x 0 - y 0| := abs_pos.2 (by linarith)
              linarith
            have hle : ‖x - y‖ ≤ 3 * a := by
              have := T402878.norm_le_two (x - y)
              simp only [PiLp.sub_apply] at this
              rw [abs_of_pos (by linarith : (0:ℝ) < x 0 - y 0)] at this
              have : |x 1 - y 1| ≤ a := by rw [abs_le]; constructor <;> linarith
              linarith
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hpos.le hle _
        _ ≤ ∫⁻ y in U', F x y := lintegral_mono_set hBU
    have htop : (∫⁻ x in U', ∫⁻ y in U', F x y) = ⊤ := by
      apply eq_top_iff.2
      calc (⊤ : ENNReal) = ∫⁻ x in S, ENNReal.ofReal ((2 / 27) * (x 0)⁻¹) :=
            (T402878.div_top δ (2 / 27) hδ0 (by norm_num)).symm
        _ ≤ ∫⁻ x in S, ∫⁻ y in U', F x y := setLIntegral_mono' hSm hinner
        _ ≤ ∫⁻ x in U', ∫⁻ y in U', F x y := lintegral_mono_set hSU
    have := (hX 0).2
    rw [← hY] at this
    have h2 := lt_of_le_of_lt hlow this
    rw [htop] at h2
    exact lt_irrefl _ h2

theorem OMA.solution : type_of% @OMA.S_mo_402878.main := sol402878
