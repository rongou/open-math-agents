import OMAStatements.S_mo_267347
import Mathlib

namespace OMA_Helpers

open Set MeasureTheory Metric Real
open scoped RealInnerProductSpace Pointwise

def J (C : Set (ℝ × ℝ)) : Set ℝ := Ioo (-π) π ∩ {θ | (cos θ, sin θ) ∈ C}

theorem cos_nonneg_iff {θ : ℝ} (h1 : -π < θ) (h2 : θ < π) :
    0 ≤ cos θ ↔ θ ∈ Icc (-(π/2)) (π/2) := by
  refine ⟨fun h => ?_, cos_nonneg_of_mem_Icc⟩
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · have := cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith) (by linarith)
    rw [cos_neg] at this; linarith
  · have := cos_neg_of_pi_div_two_lt_of_lt (x := θ) hn (by linarith)
    linarith

theorem J_H : J {p | 0 ≤ p.1} = Icc (-(π/2)) (π/2) := by
  ext θ
  simp only [J, mem_inter_iff, mem_Ioo, Set.mem_ofPred]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩; exact (cos_nonneg_iff h1 h2).1 h
  · intro h
    have h1 : -π < θ := by linarith [h.1, pi_pos]
    have h2 : θ < π := by linarith [h.2, pi_pos]
    exact ⟨⟨h1, h2⟩, (cos_nonneg_iff h1 h2).2 h⟩

theorem J_L {α : ℝ} (ha1 : π / 2 < α) (ha2 : α < 3 * π / 4) :
    J {p | 0 ≤ p.1 ∧ cos α * p.1 + sin α * p.2 ≤ 0} = Icc (-(π/2)) (α - π/2) := by
  ext θ
  simp only [J, mem_inter_iff, mem_Ioo, Set.mem_ofPred]
  have hcs : cos α * cos θ + sin α * sin θ = cos (α - θ) := (cos_sub α θ).symm
  rw [hcs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h, h'⟩
    have hh := (cos_nonneg_iff h1 h2).1 h
    refine ⟨hh.1, ?_⟩
    by_contra hn
    have := cos_pos_of_mem_Ioo (x := α - θ) ⟨by linarith [hh.2], by linarith⟩
    linarith
  · intro h
    have h1 : -π < θ := by linarith [h.1, pi_pos]
    have h2 : θ < π := by linarith [h.2, pi_pos]
    refine ⟨⟨h1, h2⟩, (cos_nonneg_iff h1 h2).2 ⟨h.1, by linarith [h.2]⟩, ?_⟩
    exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [h.2]) (by linarith [h.1])

theorem J_Z {α : ℝ} (ha1 : π / 2 < α) (ha2 : α < 3 * π / 4) :
    J {p | cos α * p.1 + sin α * p.2 = 0} ⊆ {α - π / 2, α - 3 * π / 2} := by
  rintro θ ⟨⟨h1, h2⟩, h⟩
  have hcs : cos α * cos θ + sin α * sin θ = cos (α - θ) := (cos_sub α θ).symm
  have h0 : cos (α - θ) = 0 := hcs.symm.trans h
  by_contra hn
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  rcases lt_trichotomy (α - θ) (3 * π / 2) with hA | hA | hA
  · rcases lt_trichotomy (α - θ) (π / 2) with hB | hB | hB
    · have := cos_pos_of_mem_Ioo (x := α - θ) ⟨by linarith, hB⟩; linarith
    · exact hn.1 (by linarith)
    · have := cos_neg_of_pi_div_two_lt_of_lt (x := α - θ) hB (by linarith); linarith
  · exact hn.2 (by linarith)
  · have := cos_pos_of_mem_Ioo (x := α - θ - 2 * π) ⟨by linarith, by linarith⟩
    rw [cos_sub_two_pi] at this; linarith

theorem J_univ : J univ = Ioo (-π) π := by
  ext θ; simp [J]

def splitCoord (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) → (ℝ × ℝ) × (Fin k → ℝ) :=
  (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin k → ℝ)).symm ∘
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)) ∘
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0) ∘
    WithLp.ofLp

theorem measurePreserving_splitCoord (k : ℕ) :
    MeasurePreserving (splitCoord k) volume volume := by
  refine (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin k → ℝ)).symm.comp ?_
  refine ((MeasurePreserving.id volume).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)).comp ?_
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin (k + 2)))

theorem splitCoord_apply (k : ℕ) (w : EuclideanSpace ℝ (Fin (k + 2))) :
    splitCoord k w = ((w 0, w 1), fun i => w i.succ.succ) := by
  simp [splitCoord, MeasurableEquiv.piFinSuccAbove_apply]
  rfl

theorem norm_sq_splitCoord (k : ℕ) (w : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + ∑ i : Fin k, (w i.succ.succ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  ring

theorem measurable_sum_sq (k : ℕ) : Measurable (fun y : Fin k → ℝ => ∑ i, (y i) ^ 2) :=
  Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2

noncomputable def radVol (k : ℕ) (s : ℝ) : ENNReal :=
  volume {y : Fin k → ℝ | 0 < s + ∑ i, (y i) ^ 2 ∧ s + ∑ i, (y i) ^ 2 < 1}

theorem measurable_radVol_sq (k : ℕ) : Measurable (fun r : ℝ => radVol k (r ^ 2)) := by
  have hm : Measurable (fun q : ℝ × (Fin k → ℝ) => q.1 ^ 2 + ∑ i, (q.2 i) ^ 2) :=
    (measurable_fst.pow_const 2).add ((measurable_sum_sq k).comp measurable_snd)
  have hset : MeasurableSet {q : ℝ × (Fin k → ℝ) |
      0 < q.1 ^ 2 + ∑ i, (q.2 i) ^ 2 ∧ q.1 ^ 2 + ∑ i, (q.2 i) ^ 2 < 1} :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have heq : (fun r : ℝ => radVol k (r ^ 2)) = fun r =>
      ∫⁻ y : Fin k → ℝ, ({q : ℝ × (Fin k → ℝ) |
        0 < q.1 ^ 2 + ∑ i, (q.2 i) ^ 2 ∧ q.1 ^ 2 + ∑ i, (q.2 i) ^ 2 < 1}.indicator 1) (r, y) := by
    ext r
    have h1 := lintegral_indicator_one (μ := (volume : Measure (Fin k → ℝ)))
      (hset.preimage (measurable_prodMk_left (x := r)))
    exact h1.symm
  rw [heq]
  exact Measurable.lintegral_prod_right' (measurable_one.indicator hset)

noncomputable def radConst (k : ℕ) : ENNReal :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * radVol k (r ^ 2)

theorem volume_cone_ball {k : ℕ} (C : Set (ℝ × ℝ)) (hCm : MeasurableSet C)
    (hC : ∀ r : ℝ, 0 < r → ∀ p : ℝ × ℝ, r • p ∈ C ↔ p ∈ C) :
    volume {w : EuclideanSpace ℝ (Fin (k + 2)) |
      w ∈ ball 0 1 \ {0} ∧ (w 0, w 1) ∈ C} =
      radConst k * volume (J C) := by
  let S : Set ((ℝ × ℝ) × (Fin k → ℝ)) :=
    {q | q.1 ∈ C ∧ 0 < q.1.1 ^ 2 + q.1.2 ^ 2 + ∑ i, (q.2 i) ^ 2 ∧
      q.1.1 ^ 2 + q.1.2 ^ 2 + ∑ i, (q.2 i) ^ 2 < 1}
  have hmS : Measurable (fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
      q.1.1 ^ 2 + q.1.2 ^ 2 + ∑ i, (q.2 i) ^ 2) :=
    (((measurable_fst.comp measurable_fst).pow_const 2).add
      ((measurable_snd.comp measurable_fst).pow_const 2)).add
      ((measurable_sum_sq k).comp measurable_snd)
  have hSm : MeasurableSet S :=
    (hCm.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const hmS).inter (measurableSet_lt hmS measurable_const))
  have hpre : {w : EuclideanSpace ℝ (Fin (k + 2)) |
      w ∈ ball 0 1 \ {0} ∧ (w 0, w 1) ∈ C} = splitCoord k ⁻¹' S := by
    ext w
    simp only [Set.mem_ofPred, mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
      mem_preimage, S, splitCoord_apply]
    have hns : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + ∑ i : Fin k, w i.succ.succ ^ 2 :=
      norm_sq_splitCoord k w
    constructor
    · rintro ⟨⟨h1, h0⟩, hC1⟩
      refine ⟨hC1, ?_, ?_⟩
      · rw [← hns]; have := norm_pos_iff.mpr h0; positivity
      · rw [← hns]; nlinarith [norm_nonneg w]
    · rintro ⟨hC1, hpos, hlt⟩
      refine ⟨⟨?_, ?_⟩, hC1⟩
      · rw [← hns] at hlt; nlinarith [norm_nonneg w]
      · intro hw; subst hw; simp at hpos
  rw [hpre, (measurePreserving_splitCoord k).measure_preimage hSm.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  have hind : (fun p : ℝ × ℝ => volume (Prod.mk p ⁻¹' S)) =
      C.indicator (fun p => radVol k (p.1 ^ 2 + p.2 ^ 2)) := by
    ext p
    by_cases hp : p ∈ C
    · simp [S, radVol, hp, add_assoc]
    · simp [S, hp]
  rw [hind, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have hJ : MeasurableSet (J C) :=
    measurableSet_Ioo.inter (hCm.preimage (measurable_cos.prodMk measurable_sin))
  have hfun : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 • C.indicator (fun p : ℝ × ℝ => radVol k (p.1 ^ 2 + p.2 ^ 2))
        (polarCoord.symm p) =
      (Ioi (0 : ℝ) ×ˢ J C).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * radVol k (p.1 ^ 2)) p := by
    rintro ⟨r, θ⟩ ⟨hr : 0 < r, hθ⟩
    rw [polarCoord_symm_apply]
    have hsmul : (r * cos θ, r * sin θ) = r • (cos θ, sin θ) := rfl
    have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      calc (r * cos θ) ^ 2 + (r * sin θ) ^ 2
        _ = r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [cos_sq_add_sin_sq]
        _ = r ^ 2 := mul_one _
    by_cases hCθ : (cos θ, sin θ) ∈ C
    · have hpC : (r * cos θ, r * sin θ) ∈ C := hsmul ▸ (hC r hr _).mpr hCθ
      have hpJ : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ J C := ⟨hr, hθ, hCθ⟩
      simp [hpC, hpJ, hsq, smul_eq_mul]
    · have hpC : (r * cos θ, r * sin θ) ∉ C := fun h => hCθ ((hC r hr _).mp (hsmul ▸ h))
      have hpJ : (r, θ) ∉ Ioi (0 : ℝ) ×ˢ J C := fun h => hCθ h.2.2
      simp [hpC, hpJ]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun]
  have hsub : Ioi (0 : ℝ) ×ˢ J C ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π :=
    prod_mono_right (fun θ hθ => hθ.1)
  rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  rw [indicator_indicator, inter_eq_right.mpr hsub]
  rw [Measure.volume_eq_prod]
  have hind2 : (Ioi (0 : ℝ) ×ˢ J C).indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * radVol k (p.1 ^ 2)) =
      fun p : ℝ × ℝ => ((Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal r * radVol k (r ^ 2)) p.1) *
        ((J C).indicator 1 p.2) := by
    ext ⟨r, θ⟩
    by_cases hr : r ∈ Ioi (0 : ℝ) <;> by_cases hθ : θ ∈ J C <;> simp [hr, hθ]
  rw [hind2, lintegral_prod_mul]
  · simp [radConst, lintegral_indicator measurableSet_Ioi, lintegral_indicator_one hJ]
  · exact (ENNReal.measurable_ofReal.mul (measurable_radVol_sq k)).indicator measurableSet_Ioi |>.aemeasurable
  · exact (measurable_one.indicator hJ).aemeasurable

theorem radConst_ne_zero_ne_top (k : ℕ) : radConst k ≠ 0 ∧ radConst k ≠ ⊤ := by
  have hv := volume_cone_ball (k := k) Set.univ MeasurableSet.univ (fun _ _ _ => Iff.rfl)
  have hset : {w : EuclideanSpace ℝ (Fin (k + 2)) |
      w ∈ ball 0 1 \ {0} ∧ (w 0, w 1) ∈ (univ : Set (ℝ × ℝ))} = ball 0 1 \ {0} := by
    ext w; simp
  rw [hset, J_univ, Real.volume_Ioo] at hv
  have hpi2 : (π - -π) = 2 * π := by ring
  rw [hpi2] at hv
  have hpos_pi : ENNReal.ofReal (2 * π) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let w0 : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 (fun i => if i = 0 then (1 / 2 : ℝ) else 0)
  have hw0_norm : ‖w0‖ = 1 / 2 := by
    have hns : ‖w0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w0, Finset.sum_ite_eq']
    nlinarith [norm_nonneg w0]
  have hw0_mem : w0 ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hw0_norm]; norm_num
    · intro h; rw [h, norm_zero] at hw0_norm; norm_num at hw0_norm
  have hpos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 \ {0}) :=
    (isOpen_ball.sdiff isClosed_singleton).measure_pos volume ⟨w0, hw0_mem⟩
  have htop : volume (ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 \ {0}) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  constructor
  · intro h0
    rw [h0, zero_mul] at hv
    exact hpos.ne' hv
  · intro hinf
    rw [hinf, ENNReal.top_mul hpos_pi] at hv
    exact htop.ne hv

theorem toSphere_cone {k : ℕ} (b : OrthonormalBasis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (C : Set (ℝ × ℝ)) (hCm : MeasurableSet C)
    (hC : ∀ r : ℝ, 0 < r → ∀ p : ℝ × ℝ, r • p ∈ C ↔ p ∈ C) :
    (volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))).toSphere
      {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 |
        (b.repr (z : EuclideanSpace ℝ (Fin (k + 2))) 0,
          b.repr (z : EuclideanSpace ℝ (Fin (k + 2))) 1) ∈ C} =
      ↑(k + 2) * radConst k * volume (J C) := by
  let s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
    {z | (b.repr (z : EuclideanSpace ℝ (Fin (k + 2))) 0,
      b.repr (z : EuclideanSpace ℝ (Fin (k + 2))) 1) ∈ C}
  have hmeas_map : Measurable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 =>
      (b.repr (z : EuclideanSpace ℝ (Fin (k + 2))) 0,
        b.repr (z : EuclideanSpace ℝ (Fin (k + 2))) 1)) :=
    ((PiLp.continuous_apply 2 _ 0).comp b.repr.continuous |>.comp continuous_subtype_val).measurable.prodMk
      ((PiLp.continuous_apply 2 _ 1).comp b.repr.continuous |>.comp continuous_subtype_val).measurable
  have hsm : MeasurableSet s := hCm.preimage hmeas_map
  rw [(volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))).toSphere_apply' hsm]
  rw [finrank_euclideanSpace_fin]
  have hsmul : Set.Ioo (0 : ℝ) 1 • Subtype.val '' s =
      {w : EuclideanSpace ℝ (Fin (k + 2)) |
        w ∈ ball 0 1 \ {0} ∧ (b.repr w 0, b.repr w 1) ∈ C} := by
    ext w
    simp only [mem_smul, mem_Ioo, mem_image, Set.mem_ofPred, Subtype.exists, mem_sphere_zero_iff_norm,
      exists_and_right, exists_eq_right, mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
      s]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, z, ⟨hz, hCz⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [norm_smul, Real.norm_of_nonneg hr0.le, hz] using hr1
      · intro h0
        have hnr : ‖r • z‖ = r := by simp [norm_smul, Real.norm_of_nonneg hr0.le, hz]
        rw [h0, norm_zero] at hnr
        linarith
      · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        exact (hC r hr0 _).mpr hCz
    · rintro ⟨⟨hw1, hw0⟩, hCw⟩
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine ⟨‖w‖, ⟨hnw, hw1⟩, ‖w‖⁻¹ • w, ⟨?_, ?_⟩, ?_⟩
      · simp [norm_smul, hnw.ne']
      · have hinv : 0 < ‖w‖⁻¹ := inv_pos.mpr hnw
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        exact (hC _ hinv _).mpr hCw
      · simp [smul_smul, hnw.ne']
  rw [hsmul]
  let B : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
    {w | w ∈ ball 0 1 \ {0} ∧ (w 0, w 1) ∈ C}
  have hpre : {w : EuclideanSpace ℝ (Fin (k + 2)) |
      w ∈ ball 0 1 \ {0} ∧ (b.repr w 0, b.repr w 1) ∈ C} = b.repr ⁻¹' B := by
    ext w
    simp [B, mem_ball, dist_zero_right, b.repr.norm_map]
  have hmB : MeasurableSet B := by
    refine (isOpen_ball.sdiff isClosed_singleton).measurableSet.inter ?_
    exact hCm.preimage (((PiLp.continuous_apply 2 _ 0).measurable).prodMk
      ((PiLp.continuous_apply 2 _ 1).measurable))
  rw [hpre, (b.repr.measurePreserving).measure_preimage hmB.nullMeasurableSet]
  rw [volume_cone_ball C hCm hC, mul_assoc]

theorem exists_basis_pair {k : ℕ} (x y : OMA.S_mo_267347.Sphere (k + 2)) (α : ℝ)
    (ha1 : π / 2 < α) (ha2 : α < 3 * π / 4)
    (hxy : inner ℝ (x : OMA.S_mo_267347.Space (k + 2)) (y : OMA.S_mo_267347.Space (k + 2)) = cos α) :
    ∃ b : OrthonormalBasis (Fin (k + 2)) ℝ (OMA.S_mo_267347.Space (k + 2)),
      b 0 = (x : OMA.S_mo_267347.Space (k + 2)) ∧
      b 1 = (sin α)⁻¹ • ((y : OMA.S_mo_267347.Space (k + 2)) -
        cos α • (x : OMA.S_mo_267347.Space (k + 2))) := by
  have hx : ‖(x : OMA.S_mo_267347.Space (k + 2))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖(y : OMA.S_mo_267347.Space (k + 2))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let e1 : OMA.S_mo_267347.Space (k + 2) :=
    (sin α)⁻¹ • ((y : OMA.S_mo_267347.Space (k + 2)) -
      cos α • (x : OMA.S_mo_267347.Space (k + 2)))
  have hxe1 : inner ℝ (x : OMA.S_mo_267347.Space (k + 2)) e1 = 0 := by
    simp [e1, inner_smul_right, inner_sub_right, hxy, hx]
  have he1 : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      have h1 : ‖(y : OMA.S_mo_267347.Space (k + 2)) -
          cos α • (x : OMA.S_mo_267347.Space (k + 2))‖ ^ 2 = sin α ^ 2 := by
        rw [norm_sub_sq_real, hy, norm_smul, Real.norm_eq_abs, hx, mul_one,
          inner_smul_right, real_inner_comm, hxy]
        nlinarith [cos_sq_add_sin_sq α, sq_abs (cos α)]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hsin.ne')]
    nlinarith [norm_nonneg e1]
  let v : Fin (k + 2) → OMA.S_mo_267347.Space (k + 2) := fun i => if i = 0 then x else e1
  have horth : Orthonormal ℝ (({0, 1} : Set (Fin (k + 2))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [v, hx]
    · simp [v, hxe1]
    · simp [v, real_inner_comm, hxe1]
    · simp [v, he1]
  have hcard : Module.finrank ℝ (OMA.S_mo_267347.Space (k + 2)) = Fintype.card (Fin (k + 2)) := by
    simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, ?_, ?_⟩
  · simpa [v] using hb 0 (by simp)
  · simpa [v] using hb 1 (by simp)

theorem covered_sandwich {n m : ℕ} (y : OMA.S_mo_267347.Sphere n) :
    {a : Fin m → OMA.S_mo_267347.Sphere n |
      ∃ i, 0 < inner ℝ (y : OMA.S_mo_267347.Space n) (a i : OMA.S_mo_267347.Space n)} ⊆
      OMA.S_mo_267347.covered (m := m) y ∧
    OMA.S_mo_267347.covered (m := m) y ⊆
      {a : Fin m → OMA.S_mo_267347.Sphere n |
        ∃ i, 0 ≤ inner ℝ (y : OMA.S_mo_267347.Space n) (a i : OMA.S_mo_267347.Space n)} := by
  constructor
  · rintro a ⟨i, hi⟩
    set c := inner ℝ (y : OMA.S_mo_267347.Space n) (a i : OMA.S_mo_267347.Space n)
    have hc2 : 0 < c ^ 2 / 2 := by positivity
    have hcont : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hcosδ⟩ := hcont (c ^ 2 / 2) hc2
    let β := min (δ / 2) (π / 8)
    have hβ1 : 0 < β := lt_min (by linarith) (by positivity)
    have hβ2 : β < π / 4 := (min_le_right _ _).trans_lt (by linarith [pi_pos])
    refine ⟨β, ⟨hβ1, hβ2⟩, fun z hz => mem_iUnion.mpr ⟨i, ?_⟩⟩
    rw [OMA.S_mo_267347.cap, Set.mem_ofPred, cos_pi_div_two]
    rw [OMA.S_mo_267347.cap, Set.mem_ofPred] at hz
    have hβδ : dist β 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ1]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hcos_close : 1 - cos β < c ^ 2 / 2 := by
      have := hcosδ hβδ
      rw [cos_zero, Real.dist_eq] at this
      linarith [le_abs_self (1 - cos β), abs_sub_comm (cos β) 1]
    have hz_norm : ‖(z : OMA.S_mo_267347.Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hy_norm : ‖(y : OMA.S_mo_267347.Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have ha_norm : ‖(a i : OMA.S_mo_267347.Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp (a i).2
    have hdiff_sq : ‖(z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n)‖ ^ 2 < c ^ 2 := by
      rw [norm_sub_sq_real, hz_norm, hy_norm]
      linarith
    have hdiff_lt : ‖(z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n)‖ < c := by
      nlinarith [norm_nonneg ((z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n))]
    have hcs : inner ℝ ((z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n))
        (a i : OMA.S_mo_267347.Space n) ≥
        -‖(z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n)‖ := by
      have := abs_real_inner_le_norm
        ((z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n))
        (a i : OMA.S_mo_267347.Space n)
      rw [ha_norm, mul_one] at this
      linarith [neg_le_abs (inner ℝ ((z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n))
        (a i : OMA.S_mo_267347.Space n))]
    have hsplit : inner ℝ (z : OMA.S_mo_267347.Space n) (a i : OMA.S_mo_267347.Space n) =
        c + inner ℝ ((z : OMA.S_mo_267347.Space n) - (y : OMA.S_mo_267347.Space n))
          (a i : OMA.S_mo_267347.Space n) := by
      simp [c, inner_sub_left]
    linarith
  · rintro a ⟨β, ⟨hβ1, hβ2⟩, hsub⟩
    have hy_mem : y ∈ OMA.S_mo_267347.cap y β := by
      rw [OMA.S_mo_267347.cap, Set.mem_ofPred, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp y.2, one_pow]
      exact cos_le_one β
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hsub hy_mem)
    rw [OMA.S_mo_267347.cap, Set.mem_ofPred, cos_pi_div_two] at hyi
    exact ⟨i, hyi⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_267347.main := by
  intro n m x y α ha1 ha2 hxy
  rcases n with _ | _ | k
  · exfalso
    have hx := mem_sphere_zero_iff_norm.mp x.2
    rw [Subsingleton.elim (x : OMA.S_mo_267347.Space 0) 0, norm_zero] at hx
    norm_num at hx
  · exfalso
    have hx : ‖(x : OMA.S_mo_267347.Space 1)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hy : ‖(y : OMA.S_mo_267347.Space 1)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have hinner : inner ℝ (x : OMA.S_mo_267347.Space 1) (y : OMA.S_mo_267347.Space 1) =
        (x : OMA.S_mo_267347.Space 1) 0 * (y : OMA.S_mo_267347.Space 1) 0 := by
      simp [PiLp.inner_apply, mul_comm]
    have hx0 : ((x : OMA.S_mo_267347.Space 1) 0) ^ 2 = 1 := by
      have hsq : ‖(x : OMA.S_mo_267347.Space 1)‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_one] using hsq
    have hy0 : ((y : OMA.S_mo_267347.Space 1) 0) ^ 2 = 1 := by
      have hsq : ‖(y : OMA.S_mo_267347.Space 1)‖ ^ 2 = 1 := by rw [hy, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_one] using hsq
    have hcos_sq : Real.cos α ^ 2 = 1 := by
      rw [← hxy, hinner, mul_pow, hx0, hy0, one_mul]
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith [Real.cos_sq_add_sin_sq α]
  · obtain ⟨b, hb0, hb1⟩ := OMA_Helpers.exists_basis_pair x y α ha1 ha2 hxy
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hrep0 : ∀ z : OMA.S_mo_267347.Space (k + 2),
        b.repr z 0 = inner ℝ (x : OMA.S_mo_267347.Space (k + 2)) z := by
      intro z; rw [b.repr_apply_apply, hb0]
    have hrep1 : ∀ z : OMA.S_mo_267347.Space (k + 2),
        Real.cos α * b.repr z 0 + Real.sin α * b.repr z 1 =
          inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) z := by
      intro z
      rw [b.repr_apply_apply, b.repr_apply_apply, hb0, hb1, inner_smul_left, inner_sub_left,
        inner_smul_left]
      simp only [conj_trivial]
      field_simp [hsin.ne']
      ring
    let H : Set (ℝ × ℝ) := {p | 0 ≤ p.1}
    let L : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ Real.cos α * p.1 + Real.sin α * p.2 ≤ 0}
    let Z : Set (ℝ × ℝ) := {p | Real.cos α * p.1 + Real.sin α * p.2 = 0}
    have hHm : MeasurableSet H := measurableSet_le measurable_const measurable_fst
    have hLm : MeasurableSet L := hHm.inter
      (measurableSet_le ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)) measurable_const)
    have hZm : MeasurableSet Z :=
      (isClosed_eq ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_const).measurableSet
    have hHc : ∀ r : ℝ, 0 < r → ∀ p : ℝ × ℝ, r • p ∈ H ↔ p ∈ H := by
      intro r hr p; simp only [H, Set.mem_ofPred, Prod.smul_fst, smul_eq_mul]
      exact mul_nonneg_iff_of_pos_left hr
    have hLc : ∀ r : ℝ, 0 < r → ∀ p : ℝ × ℝ, r • p ∈ L ↔ p ∈ L := by
      intro r hr p
      simp only [L, Set.mem_ofPred, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have heq : Real.cos α * (r * p.1) + Real.sin α * (r * p.2) =
          r * (Real.cos α * p.1 + Real.sin α * p.2) := by ring
      rw [heq, mul_nonneg_iff_of_pos_left hr]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
    have hZc : ∀ r : ℝ, 0 < r → ∀ p : ℝ × ℝ, r • p ∈ Z ↔ p ∈ Z := by
      intro r hr p
      simp only [Z, Set.mem_ofPred, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have heq : Real.cos α * (r * p.1) + Real.sin α * (r * p.2) =
          r * (Real.cos α * p.1 + Real.sin α * p.2) := by ring
      rw [heq, mul_eq_zero, or_iff_right hr.ne']
    have hcap_eq : OMA.S_mo_267347.cap x (Real.pi / 2) =
        {z : OMA.S_mo_267347.Sphere (k + 2) | (b.repr z 0, b.repr z 1) ∈ H} := by
      ext z
      simp only [OMA.S_mo_267347.cap, H, Set.mem_ofPred, Real.cos_pi_div_two, hrep0,
        real_inner_comm]
    have hinter_eq : OMA.S_mo_267347.cap x (Real.pi / 2) ∩
        {z : OMA.S_mo_267347.Sphere (k + 2) |
          inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) ≤ 0} =
        {z : OMA.S_mo_267347.Sphere (k + 2) | (b.repr z 0, b.repr z 1) ∈ L} := by
      ext z
      simp only [OMA.S_mo_267347.cap, L, Set.mem_inter_iff, Set.mem_ofPred,
        Real.cos_pi_div_two]
      rw [← hrep1, hrep0, real_inner_comm]
    have hzero_eq : {z : OMA.S_mo_267347.Sphere (k + 2) |
          inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0} =
        {z : OMA.S_mo_267347.Sphere (k + 2) | (b.repr z 0, b.repr z 1) ∈ Z} := by
      ext z
      simp only [Z, Set.mem_ofPred, hrep1]
    have hcap_vol : (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_267347.Space (k + 2))).toSphere
        (OMA.S_mo_267347.cap x (Real.pi / 2)) =
        ↑(k + 2) * OMA_Helpers.radConst k * ENNReal.ofReal Real.pi := by
      rw [hcap_eq, OMA_Helpers.toSphere_cone b H hHm hHc, OMA_Helpers.J_H, Real.volume_Icc]
      have hsub : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
      rw [hsub]
    have hinter_vol : (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_267347.Space (k + 2))).toSphere
        (OMA.S_mo_267347.cap x (Real.pi / 2) ∩
          {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) ≤ 0}) =
        ↑(k + 2) * OMA_Helpers.radConst k * ENNReal.ofReal α := by
      rw [hinter_eq, OMA_Helpers.toSphere_cone b L hLm hLc, OMA_Helpers.J_L ha1 ha2, Real.volume_Icc]
      have hsub : α - Real.pi / 2 - -(Real.pi / 2) = α := by ring
      rw [hsub]
    have hzero_vol : (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_267347.Space (k + 2))).toSphere
        {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0} = 0 := by
      rw [hzero_eq, OMA_Helpers.toSphere_cone b Z hZm hZc]
      have hJ0 : MeasureTheory.volume (OMA_Helpers.J Z) = 0 :=
        MeasureTheory.measure_mono_null (OMA_Helpers.J_Z ha1 ha2)
          ((Set.toFinite _).measure_zero _)
      rw [hJ0, mul_zero]
    have hK := OMA_Helpers.radConst_ne_zero_ne_top k
    have hcap_ne0 : (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_267347.Space (k + 2))).toSphere
        (OMA.S_mo_267347.cap x (Real.pi / 2)) ≠ 0 := by
      rw [hcap_vol]
      exact mul_ne_zero (mul_ne_zero (by positivity) hK.1)
        (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    have hcap_netop : (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_267347.Space (k + 2))).toSphere
        (OMA.S_mo_267347.cap x (Real.pi / 2)) ≠ ⊤ := by
      rw [hcap_vol]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.2)
        ENNReal.ofReal_ne_top
    have : MeasureTheory.IsProbabilityMeasure (OMA.S_mo_267347.hemisLaw x) :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite hcap_ne0 hcap_netop
    have hcap_meas : MeasurableSet (OMA.S_mo_267347.cap x (Real.pi / 2)) :=
      isClosed_le continuous_const (continuous_subtype_val.inner continuous_const) |>.measurableSet
    have hhemis_zero : OMA.S_mo_267347.hemisLaw x
        {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0} = 0 := by
      rw [OMA.S_mo_267347.hemisLaw, ProbabilityTheory.cond_apply hcap_meas]
      have hle : (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_267347.Space (k + 2))).toSphere
          (OMA.S_mo_267347.cap x (Real.pi / 2) ∩
            {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0}) = 0 :=
        le_antisymm ((MeasureTheory.measure_mono Set.inter_subset_right).trans hzero_vol.le) bot_le
      rw [hle, mul_zero]
    have hhemis_le : OMA.S_mo_267347.hemisLaw x
        {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) ≤ 0} =
        ENNReal.ofReal (α / Real.pi) := by
      rw [OMA.S_mo_267347.hemisLaw, ProbabilityTheory.cond_apply hcap_meas, hcap_vol, hinter_vol]
      have hC_ne0 : (↑(k + 2) * OMA_Helpers.radConst k : ENNReal) ≠ 0 :=
        mul_ne_zero (by positivity) hK.1
      have hC_netop : (↑(k + 2) * OMA_Helpers.radConst k : ENNReal) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.2
      rw [ENNReal.mul_inv (Or.inl hC_ne0) (Or.inl hC_netop)]
      calc ((↑(k + 2) * OMA_Helpers.radConst k)⁻¹ * (ENNReal.ofReal Real.pi)⁻¹) *
            ((↑(k + 2) * OMA_Helpers.radConst k) * ENNReal.ofReal α)
        _ = ((↑(k + 2) * OMA_Helpers.radConst k)⁻¹ * (↑(k + 2) * OMA_Helpers.radConst k)) *
            ((ENNReal.ofReal Real.pi)⁻¹ * ENNReal.ofReal α) := by ring
        _ = 1 * ((ENNReal.ofReal Real.pi)⁻¹ * ENNReal.ofReal α) := by
            rw [ENNReal.inv_mul_cancel hC_ne0 hC_netop]
        _ = ENNReal.ofReal (α / Real.pi) := by
            rw [one_mul, ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos Real.pi_pos]
    have hhemis_lt : OMA.S_mo_267347.hemisLaw x
        {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) < 0} =
        ENNReal.ofReal (α / Real.pi) := by
      have hunion : ({z : OMA.S_mo_267347.Sphere (k + 2) |
            inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) ≤ 0}) =
          ({z : OMA.S_mo_267347.Sphere (k + 2) |
            inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) < 0} ∪
          {z : OMA.S_mo_267347.Sphere (k + 2) |
            inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0}) := by
        ext z; simp [le_iff_lt_or_eq]
      have hle1 : OMA.S_mo_267347.hemisLaw x
          {z : OMA.S_mo_267347.Sphere (k + 2) |
            inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) < 0} ≤
          OMA.S_mo_267347.hemisLaw x
            {z : OMA.S_mo_267347.Sphere (k + 2) |
              inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) ≤ 0} :=
        MeasureTheory.measure_mono (fun _ h => by simp only [Set.mem_ofPred] at h ⊢; exact le_of_lt h)
      have hle2 : OMA.S_mo_267347.hemisLaw x
          {z : OMA.S_mo_267347.Sphere (k + 2) |
            inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) ≤ 0} ≤
          OMA.S_mo_267347.hemisLaw x
            {z : OMA.S_mo_267347.Sphere (k + 2) |
              inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) < 0} := by
        rw [hunion]
        exact (MeasureTheory.measure_union_le _ _).trans (by simp [hhemis_zero])
      exact (le_antisymm hle1 hle2).trans hhemis_le
    let μm := MeasureTheory.Measure.pi (fun _ : Fin m => OMA.S_mo_267347.hemisLaw x)
    let Uopen : Set (Fin m → OMA.S_mo_267347.Sphere (k + 2)) :=
      {a | ∃ i, 0 < inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (a i : OMA.S_mo_267347.Space (k + 2))}
    let Uclosed : Set (Fin m → OMA.S_mo_267347.Sphere (k + 2)) :=
      {a | ∃ i, 0 ≤ inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (a i : OMA.S_mo_267347.Space (k + 2))}
    have hsnd := OMA_Helpers.covered_sandwich (m := m) y
    have hdiff_null : μm (Uclosed \ Uopen) = 0 := by
      have hsub : Uclosed \ Uopen ⊆ ⋃ i : Fin m, (fun a : Fin m → OMA.S_mo_267347.Sphere (k + 2) => a i) ⁻¹'
          {z | inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0} := by
        rintro a ⟨⟨i, hi⟩, hnot⟩
        simp only [Uopen, Set.mem_ofPred, not_exists, not_lt] at hnot
        exact Set.mem_iUnion.mpr ⟨i, le_antisymm (hnot i) hi⟩
      refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun i => ?_)
      have hzm : MeasurableSet
          {z : OMA.S_mo_267347.Sphere (k + 2) |
            inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) = 0} :=
        isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
      rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin m => OMA.S_mo_267347.hemisLaw x) i).measure_preimage
        hzm.nullMeasurableSet]
      exact hhemis_zero
    have hcov_eq : μm (OMA.S_mo_267347.covered (m := m) y) = μm Uclosed := by
      refine le_antisymm (MeasureTheory.measure_mono hsnd.2) ?_
      have h1 : μm Uclosed ≤ μm Uopen := by
        calc μm Uclosed
          _ ≤ μm (Uopen ∪ (Uclosed \ Uopen)) := MeasureTheory.measure_mono (fun a ha => by
              by_cases h : a ∈ Uopen <;> simp [ha, h])
          _ ≤ μm Uopen + μm (Uclosed \ Uopen) := MeasureTheory.measure_union_le _ _
          _ = μm Uopen := by simp [hdiff_null]
      exact h1.trans (MeasureTheory.measure_mono hsnd.1)
    have hUclosed_meas : MeasurableSet Uclosed := by
      have heq : Uclosed = ⋃ i : Fin m, (fun a : Fin m → OMA.S_mo_267347.Sphere (k + 2) => a i) ⁻¹'
          {z | 0 ≤ inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2))} := by
        ext a; simp [Uclosed]
      rw [heq]
      refine MeasurableSet.iUnion fun i => ?_
      exact (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet.preimage
        (measurable_pi_apply i)
    have hcompl_eq : Uclosedᶜ = Set.univ.pi (fun _ : Fin m =>
        {z : OMA.S_mo_267347.Sphere (k + 2) |
          inner ℝ (y : OMA.S_mo_267347.Space (k + 2)) (z : OMA.S_mo_267347.Space (k + 2)) < 0}) := by
      ext a
      simp [Uclosed]
    have hα0 : 0 ≤ α / Real.pi := div_nonneg (by linarith [Real.pi_pos]) Real.pi_pos.le
    have hcompl_vol : μm Uclosedᶜ = ENNReal.ofReal ((α / Real.pi) ^ m) := by
      rw [hcompl_eq, MeasureTheory.Measure.pi_pi]
      simp only [hhemis_lt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow hα0]
    have hreal_eq : μm.real (OMA.S_mo_267347.covered (m := m) y) = μm.real Uclosed := by
      simp [MeasureTheory.measureReal_def, hcov_eq]
    rw [hreal_eq]
    have hcompl_real : μm.real Uclosedᶜ = (α / Real.pi) ^ m := by
      simp [MeasureTheory.measureReal_def, hcompl_vol,
        ENNReal.toReal_ofReal (pow_nonneg hα0 m)]
    have hprob : μm.real Uclosed + μm.real Uclosedᶜ = 1 := by
      have := MeasureTheory.measureReal_add_measureReal_compl (μ := μm) hUclosed_meas
      simpa using this
    linarith
