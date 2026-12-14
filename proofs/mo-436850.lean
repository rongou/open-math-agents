import OMAStatements.S_mo_436850

-- Problem: Functions whose zero extension are in $H^1$
-- Upstream: formal-conjectures statements/mo-436850.lean:0 (declaration OMA.S_mo_436850.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)


open MeasureTheory
open scoped ENNReal ContDiff
open OMA.S_mo_436850

namespace OMA.P_mo_436850

variable {n : ℕ}

noncomputable def tent (c : E n) (r : ℝ) : E n → ℝ := fun x => max (r - dist x c) 0

theorem tent_lip (c : E n) (r : ℝ) : LipschitzWith 1 (tent c r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [tent, Real.dist_eq, NNReal.coe_one, one_mul]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_dist_sub_le x y c
  rw [show r - dist x c - (r - dist y c) = -(dist x c - dist y c) by ring, abs_neg]
  exact h

theorem tent_bound (c : E n) {r : ℝ} (hr : 0 ≤ r) (x : E n) : ‖tent c r x‖ ≤ r := by
  simp only [tent, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [dist_nonneg (x := x) (y := c)]) hr

theorem tent_ibp (c : E n) (r : ℝ) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : E n) :
    (∫ x, tent c r x * fderiv ℝ φ x v) = -(∫ x, fderiv ℝ (tent c r) x v * φ x) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have key := (tent_lip c r).integral_lineDeriv_mul_eq hC hφc v (μ := volume)
  have hdφ : ∀ x, DifferentiableAt ℝ φ x := fun x => hφ.differentiable (by simp) x
  have h1 : (fun x => lineDeriv ℝ φ x (-v) * tent c r x) =
      fun x => -(tent c r x * fderiv ℝ φ x v) := by
    funext x
    rw [(hdφ x).lineDeriv_eq_fderiv, map_neg]
    ring
  have h2 : (fun x => lineDeriv ℝ (tent c r) x v * φ x) =ᵐ[volume]
      fun x => fderiv ℝ (tent c r) x v * φ x := by
    filter_upwards [(tent_lip c r).ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  rw [h1, integral_congr_ae h2, integral_neg] at key
  rw [key, neg_neg]

theorem tent_inW (c : E n) {r : ℝ} (hr : 0 ≤ r) (S : Set (E n)) :
    InW1p ⊤ S (tent c r) (fderiv ℝ (tent c r)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact memLp_top_of_bound (tent_lip c r).continuous.aestronglyMeasurable r
      (ae_of_all _ (tent_bound c hr))
  · exact memLp_top_of_bound (measurable_fderiv ℝ (tent c r)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa using norm_fderiv_le_of_lipschitz ℝ (tent_lip c r) (x₀ := x))
  · rintro φ ⟨hφ, hφc, hφS⟩ v
    have z : ∀ x ∉ S, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφS h))
    have z' : ∀ x ∉ S, fderiv ℝ φ x = 0 := fun x hx =>
      fderiv_of_notMem_tsupport ℝ (fun h => hx (hφS h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [z' x hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [z x hx])]
    exact tent_ibp c r hφ hφc v

theorem tent_eq_near (c : E n) (r : ℝ) {x : E n} (hx : dist x c < r) :
    tent c r =ᶠ[nhds x] fun y => r - ‖y - c‖ := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball c r from hx)] with y hy
  rw [Metric.mem_ball] at hy
  simp only [tent, ← dist_eq_norm]
  exact max_eq_left (by linarith)

theorem cone_contDiffAt (c : E n) (r : ℝ) {x : E n} (hx : x ≠ c) :
    ContDiffAt ℝ 1 (fun y => r - ‖y - c‖) x :=
  contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hx))

theorem tent_fderiv_contOn (c : E n) (r : ℝ) :
    ContinuousOn (fderiv ℝ (tent c r)) (Metric.ball c r \ {c}) := by
  have hA : IsOpen (Metric.ball c r \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hg : ContDiffOn ℝ 1 (fun y => r - ‖y - c‖) (Metric.ball c r \ {c}) :=
    fun x hx => (cone_contDiffAt c r (x := x) (by simpa using hx.2)).contDiffWithinAt
  refine (hg.continuousOn_fderiv_of_isOpen hA le_rfl).congr fun x hx => ?_
  exact (tent_eq_near c r hx.1).fderiv_eq

theorem ray_dist (c e : E n) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) : dist (c + t • e) c = t := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]

theorem ray_mem (c e : E n) (he : ‖e‖ = 1) {t r : ℝ} (ht : 0 < t) (htr : t < r) :
    c + t • e ∈ Metric.ball c r \ {c} := by
  refine ⟨by rw [Metric.mem_ball, ray_dist c e he ht]; exact htr, fun h => ?_⟩
  have h' : c + t • e = c := h
  have := ray_dist c e he ht
  rw [h', dist_self] at this
  linarith

theorem tent_fderiv_ray (c e : E n) (he : ‖e‖ = 1) {t r : ℝ} (ht : 0 < t) (htr : t < r) :
    fderiv ℝ (tent c r) (c + t • e) e = -1 := by
  have hmem := ray_mem c e he ht htr
  rw [(tent_eq_near c r hmem.1).fderiv_eq]
  have hd : DifferentiableAt ℝ (fun y => r - ‖y - c‖) (c + t • e) :=
    (cone_contDiffAt c r (by simpa using hmem.2)).differentiableAt one_ne_zero
  have hl : HasDerivAt (fun s : ℝ => c + t • e + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add (c + t • e)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have heq : (fun s : ℝ => r - (t + s)) =ᶠ[nhds 0]
      ((fun y => r - ‖y - c‖) ∘ fun s : ℝ => c + t • e + s • e) := by
    filter_upwards [Ioi_mem_nhds (show (-t) < 0 by linarith)] with s hs
    have hx : c + t • e + s • e - c = (t + s) • e := by rw [add_smul]; abel
    simp only [Function.comp, hx, norm_smul, he, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hs])]
  have h2 : HasDerivAt (fun s : ℝ => r - (t + s)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add t).const_sub r
  exact (h2.congr_of_eventuallyEq heq.symm).unique h1 |>.symm

theorem top_nonempty {n : ℕ} (hn : 0 < n) (Ω : Set (E n)) (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) : ¬ ZeroExtensionProperty ⊤ Ω := by
  intro h
  obtain ⟨c, hc⟩ := hne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ c hc
  have hW := tent_inW c hR.le Ω
  have hsupp : Function.support (tent c R) ⊆ Ω := by
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    by_contra hge
    exact hx (max_eq_right (by linarith [not_lt.mp hge]))
  have hWu : InW1p ⊤ Set.univ (Ω.indicator (tent c R)) (fderiv ℝ (tent c R)) := by
    rw [Set.indicator_eq_self.2 hsupp]
    exact tent_inW c hR.le _
  obtain ⟨φ, ⟨hφ, -, -⟩, hlt⟩ :=
    h _ _ hW ⟨_, hWu⟩ (ENNReal.ofReal (1/2)) (by norm_num)
  have h2 : eLpNorm (fderiv ℝ (tent c R) - fderiv ℝ φ) ⊤ (volume.restrict Ω) <
      ENNReal.ofReal (1/2) := lt_of_le_of_lt le_add_self hlt
  rw [eLpNorm_exponent_top] at h2
  have hae : ∀ᵐ x ∂volume.restrict Ω, ‖fderiv ℝ (tent c R) x - fderiv ℝ φ x‖ < 1/2 := by
    filter_upwards [ae_le_eLpNormEssSup (f := fderiv ℝ (tent c R) - fderiv ℝ φ)
      (μ := volume.restrict Ω)] with x hx
    have := hx.trans_lt h2
    rw [Pi.sub_apply, ← ofReal_norm] at this
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 this
  have hA : IsOpen (Metric.ball c R \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hcontφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hpt : ∀ x ∈ Metric.ball c R \ {c},
      ‖fderiv ℝ (tent c R) x - fderiv ℝ φ x‖ ≤ 1/2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0A, hx0⟩ := hcon
    have hco : ContinuousOn (fun x => ‖fderiv ℝ (tent c R) x - fderiv ℝ φ x‖)
        (Metric.ball c R \ {c}) :=
      ((tent_fderiv_contOn c R).sub hcontφ.continuousOn).norm
    have hSo := hco.isOpen_inter_preimage hA (isOpen_Ioi (a := (1/2 : ℝ)))
    have h' := (ae_restrict_iff' hΩ.measurableSet).1 hae
    rw [ae_iff] at h'
    have hS0 := measure_mono_null (fun x (hx : x ∈ (Metric.ball c R \ {c}) ∩
        (fun x => ‖fderiv ℝ (tent c R) x - fderiv ℝ φ x‖) ⁻¹' Set.Ioi (1/2)) => by
      simp only [Set.mem_setOf_eq, Classical.not_imp, not_lt]
      exact ⟨hball hx.1.1, le_of_lt hx.2⟩) h'
    have hE := (hSo.measure_eq_zero_iff volume).1 hS0
    have hx0S : x0 ∈ (Metric.ball c R \ {c}) ∩
        (fun x => ‖fderiv ℝ (tent c R) x - fderiv ℝ φ x‖) ⁻¹' Set.Ioi (1/2) := ⟨hx0A, hx0⟩
    rw [hE] at hx0S
    exact hx0S
  have hdir : ∀ x ∈ Metric.ball c R \ {c}, ∀ e : E n, ‖e‖ = 1 →
      |fderiv ℝ (tent c R) x e - fderiv ℝ φ x e| ≤ 1/2 := by
    intro x hx e he
    calc |fderiv ℝ (tent c R) x e - fderiv ℝ φ x e|
        = ‖(fderiv ℝ (tent c R) x - fderiv ℝ φ x) e‖ := by
          rw [ContinuousLinearMap.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (tent c R) x - fderiv ℝ φ x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1/2 := by rw [he, mul_one]; exact hpt x hx
  set e : E n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) with he_def
  have he : ‖e‖ = 1 := by simp [e]
  have hne' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hfc : Continuous fun x => fderiv ℝ φ x e := hcontφ.clm_apply continuous_const
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hfc.continuousAt (1/4) (by norm_num)
  set t := min δ R / 2 with ht_def
  have ht : 0 < t := by positivity
  have htR : t < R := by have := min_le_right δ R; linarith
  have htδ : t < δ := by have := min_le_left δ R; linarith
  have h1 := hdir _ (ray_mem c e he ht htR) e he
  have h2 := hdir _ (ray_mem c (-e) hne' ht htR) e he
  rw [tent_fderiv_ray c e he ht htR] at h1
  have hv : fderiv ℝ (tent c R) (c + t • -e) e = 1 := by
    have := tent_fderiv_ray c (-e) hne' ht htR
    rw [map_neg] at this
    linarith
  rw [hv] at h2
  have d1 := hδc (x := c + t • e) (by rw [ray_dist c e he ht]; exact htδ)
  have d2 := hδc (x := c + t • -e) (by rw [ray_dist c (-e) hne' ht]; exact htδ)
  rw [Real.dist_eq] at d1 d2
  rw [abs_le] at h1 h2
  rw [abs_lt] at d1 d2
  linarith [h1.1, h1.2, h2.1, h2.2, d1.1, d1.2, d2.1, d2.2]


/-- The empty set has the zero extension property for every exponent. -/
theorem zep_empty {n : ℕ} (p : ℝ≥0∞) : ZeroExtensionProperty p (∅ : Set (E n)) := by
  intro u D _ _ ε hε
  refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩
  simpa using hε

theorem capacity_le_of_admissible {n : ℕ} {p : ℝ≥0∞} {A V : Set (E n)} {u : E n → ℝ}
    {D : E n → E n →L[ℝ] ℝ} (hW : InW1p p Set.univ u D) (hV : IsOpen V) (hAV : A ⊆ V)
    (hae : ∀ᵐ x ∂volume.restrict V, 1 ≤ u x) :
    capacity p A ≤ eLpNorm u p volume ^ p.toReal + eLpNorm D p volume ^ p.toReal :=
  sInf_le ⟨u, D, hW, ⟨V, hV, hAV, hae⟩, rfl⟩

/-- A quasiopen Lebesgue null set has zero capacity: admissible functions only
need to exceed one almost everywhere on an open neighbourhood. -/
theorem capacity_null_quasiOpen {n : ℕ} {p : ℝ≥0∞} {U : Set (E n)} (hU : QuasiOpen p U)
    (h0 : volume U = 0) : capacity p U = 0 := by
  by_contra hne
  obtain ⟨V, hVo, hVc, hUV⟩ := hU _ (pos_iff_ne_zero.2 hne)
  obtain ⟨c, ⟨u, D, hW, ⟨V', hV'o, hVV', hae⟩, rfl⟩, hc⟩ := sInf_lt_iff.1 hVc
  have hle := capacity_le_of_admissible (A := U) hW (hUV.union hV'o)
    (fun x hx => Or.inl (Or.inl hx)) (by
      rw [ae_restrict_union_iff, ae_restrict_union_iff]
      refine ⟨⟨?_, ae_restrict_of_ae_restrict_of_subset hVV' hae⟩, hae⟩
      rw [Measure.restrict_eq_zero.2 h0]
      simp)
  exact lt_irrefl _ (hle.trans_lt hc)

theorem capacity_mono {n : ℕ} {p : ℝ≥0∞} {A B : Set (E n)} (hAB : A ⊆ B) :
    capacity p A ≤ capacity p B := by
  refine sInf_le_sInf ?_
  rintro c ⟨u, D, hW, ⟨V, hV, hBV, hae⟩, rfl⟩
  exact ⟨u, D, hW, ⟨V, hV, hAB.trans hBV, hae⟩, rfl⟩

theorem inW_zero {n : ℕ} (p : ℝ≥0∞) (S : Set (E n)) :
    InW1p p S (fun _ => (0 : ℝ)) (fun _ => (0 : E n →L[ℝ] ℝ)) := by
  refine ⟨MemLp.zero', MemLp.of_le (MemLp.zero' (ε := ℝ)) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp), fun φ _ v => ?_⟩
  simp only [zero_mul, ContinuousLinearMap.zero_apply, integral_zero, neg_zero]

theorem capacity_empty {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    capacity p (∅ : Set (E n)) = 0 := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpt
  have hle := capacity_le_of_admissible (n := n) (p := p) (A := ∅) (inW_zero p Set.univ)
    isOpen_empty (Set.empty_subset _) (by rw [Measure.restrict_empty]; simp)
  have hz1 : eLpNorm (fun _ : E n => (0 : ℝ)) p volume = 0 := eLpNorm_zero'
  have hz2 : eLpNorm (fun _ : E n => (0 : E n →L[ℝ] ℝ)) p volume = 0 :=
    le_antisymm ((eLpNorm_mono (g := fun _ : E n => (0:ℝ)) fun _ => by simp).trans_eq
      eLpNorm_zero') bot_le
  rw [hz1, hz2, ENNReal.zero_rpow_of_pos hpos, add_zero] at hle
  exact le_antisymm hle bot_le

theorem quasiOpen_inter_open {n : ℕ} {p : ℝ≥0∞} {U W : Set (E n)} (hU : QuasiOpen p U)
    (hW : IsOpen W) : QuasiOpen p (U ∩ W) := by
  intro ε hε
  obtain ⟨V, hV, hc, hUV⟩ := hU ε hε
  refine ⟨V, hV, hc, ?_⟩
  have : U ∩ W ∪ V = (U ∪ V) ∩ (W ∪ V) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    tauto
  rw [this]
  exact hUV.inter (hW.union hV)

/-- Away from the boundary of Ω the capacity condition is automatic. -/
theorem capacity_diff_of_disjoint_frontier {n : ℕ} {p : ℝ≥0∞} {Ω U : Set (E n)}
    (hΩ : IsOpen Ω) (hU : QuasiOpen p U) (h0 : volume (U \ Ω) = 0)
    (hfr : U ∩ frontier Ω = ∅) : capacity p (U \ Ω) = 0 := by
  have heq : U \ Ω = U ∩ (closure Ω)ᶜ := by
    ext x
    constructor
    · rintro ⟨hxU, hxΩ⟩
      refine ⟨hxU, fun hcl => ?_⟩
      have hxf : x ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hcl, hxΩ⟩
      have : x ∈ U ∩ frontier Ω := ⟨hxU, hxf⟩
      rw [hfr] at this
      exact this
    · rintro ⟨hxU, hxcl⟩
      exact ⟨hxU, fun hxΩ => hxcl (subset_closure hxΩ)⟩
  rw [heq] at h0 ⊢
  exact capacity_null_quasiOpen (quasiOpen_inter_open hU isClosed_closure.isOpen_compl) h0

open Filter Topology
open scoped Convolution

noncomputable def bump (n i : ℕ) : ContDiffBump (0 : E n) where
  rIn := (i + 1 : ℝ)⁻¹
  rOut := 2 * (i + 1 : ℝ)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [show 0 < (i + 1 : ℝ)⁻¹ by positivity]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def moll (i : ℕ) (u : E n → F) :=
  (bump n i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

lemma moll_smooth {u : E n → F} (hu : LocallyIntegrable u volume) (i : ℕ) :
    ContDiff ℝ ∞ (moll i u) :=
  (bump n i).hasCompactSupport_normed.contDiff_convolution_left _
    (bump n i).contDiff_normed hu

lemma moll_ae {u : E n → F} (hu : LocallyIntegrable u volume) :
    ∀ᵐ x, Tendsto (fun i => moll i u x) atTop (𝓝 (u x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump n) (K := 2) _ (Eventually.of_forall fun i => le_rfl) hu
  change Tendsto (fun i : ℕ => 2 * (i + 1 : ℝ)⁻¹) atTop (𝓝 0)
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (show Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop from
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma moll_eq (i : ℕ) (u : E n → F) (x : E n) :
    moll i u x = ∫ y, (bump n i).normed volume (x-y) • u y :=
  convolution_eq_swap _

end

variable {p : ℝ≥0∞} {u : E n → ℝ} {D : E n → E n →L[ℝ] ℝ}

lemma moll_der (hp : 1 ≤ p) (h : InW1p p Set.univ u D) (i : ℕ) (x : E n) :
    fderiv ℝ (moll i u) x = moll i D x := by
  let b := bump n i
  let k := b.normed (volume : Measure (E n))
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  rw [InW1p, Measure.restrict_univ] at h
  have hu := h.1.locallyIntegrable hp
  have hD := h.2.1.locallyIntegrable hp
  have hd := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hk.of_le (by simp)) hu x
  have hT : IsTest Set.univ (fun y => k (x-y)) :=
    ⟨hk.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x),
      Set.subset_univ _⟩
  ext v
  have hi := h.2.2 _ hT v
  have he (y : E n) : fderiv ℝ (fun z => k (x-z)) y v = -fderiv ℝ k (x-y) v := by
    have hd' := (hk.differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    rw [show (fun z => k (x-z)) = k ∘ (fun z => x-z) from rfl, hd'.fderiv]
    simp
  simp only [he, mul_neg, integral_neg, neg_inj] at hi
  rw [show fderiv ℝ (moll i u) x = _ from hd.fderiv, convolution_eq_swap, moll_eq]
  rw [ContinuousLinearMap.integral_apply, ContinuousLinearMap.integral_apply]
  · simpa only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, smul_apply, mul_comm] using hi
  · exact (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hD hk.continuous x)
  · exact (hc.fderiv ℝ).convolutionExists_right
      (ContinuousLinearMap.precompL (E n) (ContinuousLinearMap.lsmul ℝ ℝ)).flip hu
        (hk.continuous_fderiv (by simp)) x


section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E n → F}

lemma moll_jensen (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) (i : ℕ) (x : E n) :
    ‖moll i f x‖ ^ p.toReal ≤ moll i (fun y => ‖f y‖ ^ p.toReal) x := by
  let b := bump n i
  let k := b.normed (volume : Measure (E n))
  have hk : Continuous k := (b.contDiff_normed (n := ⊤)).continuous
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  let w : E n → NNReal := fun y => ⟨k (x-y), b.nonneg_normed _⟩
  have hw : Measurable w := by
    exact ((hk.comp ((continuous_const (y := x)).sub continuous_id)).subtype_mk (fun y => b.nonneg_normed _)).measurable
  let μ := volume.withDensity (fun y => (w y : ℝ≥0∞))
  have hi : ∫ _ : E n, (1 : ℝ) ∂μ = 1 := by
    rw [integral_withDensity_eq_integral_smul hw]
    change (∫ y, k (x-y) * 1) = _
    simp only [mul_one, integral_sub_left_eq_self]
    exact b.integral_normed
  have hm : IsProbabilityMeasure μ := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real] at hi
    exact isProbabilityMeasure_iff.mpr ((ENNReal.toReal_eq_one_iff _).mp hi)
  have hu : Integrable f μ := by
    rw [integrable_withDensity_iff_integrable_smul hw]
    exact hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (hf.locallyIntegrable hp) hk x
  have hpow : Integrable (fun y => ‖f y‖ ^ p.toReal) μ := by
    rw [integrable_withDensity_iff_integrable_smul hw]
    exact hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (hf.integrable_norm_rpow (by positivity) ht).locallyIntegrable hk x
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hj := (convexOn_rpow hp').map_integral_le (Real.continuous_rpow_const ENNReal.toReal_nonneg).continuousOn isClosed_Ici
    (ae_of_all _ fun y => norm_nonneg (f y)) hu.norm hpow
  have he := (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm f)
    (ENNReal.toReal_nonneg (a := p))).trans hj
  rw [integral_withDensity_eq_integral_smul hw, integral_withDensity_eq_integral_smul hw] at he
  rw [moll_eq, moll_eq]
  exact he


lemma sum_bound (hp : 1 ≤ p) {f : ℕ → E n → F}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hs : ∑' i, eLpNorm (f i) p volume ≠ ⊤) :
    MemLp (fun x => ∑' i, ‖f i x‖) p volume ∧
    eLpNorm (fun x => ∑' i, ‖f i x‖) p volume ≤ ∑' i, eLpNorm (f i) p volume := by
  let g := fun i x => ‖f i x‖
  have hg : ∀ i, AEStronglyMeasurable (g i) volume := fun i => (hf i).norm
  suffices h : eLpNorm (fun x => ∑' i, g i x) p volume ≤ ∑' i, eLpNorm (f i) p volume from
    ⟨⟨AEStronglyMeasurable.tsum hg, h.trans_lt (lt_top_iff_ne_top.2 hs)⟩, h⟩
  apply Lp.eLpNorm_le_of_ae_tendsto (f := fun k : ℕ => ∑ i ∈ Finset.range k, g i) (u := atTop)
  · refine Eventually.of_forall fun k => (eLpNorm_sum_le (fun i _ => hg i) hp).trans ?_
    exact (Finset.sum_le_sum (fun i _ => (eLpNorm_mono (g := f i)
      (f := g i) (fun x => by simp [g])))).trans (ENNReal.sum_le_tsum _)
  · exact fun k => Finset.aestronglyMeasurable_sum _ (fun i _ => hg i)
  · filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp hf hs] with x hx
    simpa only [Finset.sum_apply, g] using hx.hasSum.tendsto_sum_nat

lemma moll_L1 {g : E n → ℝ} (hg : Integrable g volume) (hn : ∀ x, 0 ≤ g x) :
    (∀ i, Integrable (moll i g) volume) ∧
    Tendsto (fun i => eLpNorm (moll i g - g) 1 volume) atTop (𝓝 0) := by
  have hi (i : ℕ) : Integrable ((bump n i).normed volume) volume :=
    ((bump n i).contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport
      (bump n i).hasCompactSupport_normed
  have hm (i : ℕ) : Integrable (moll i g) volume := (hi i).integrable_convolution _ hg
  refine ⟨hm, ?_⟩
  have he (i : ℕ) : ∫ x, moll i g x = ∫ x, g x := by
    rw [moll, integral_convolution _ (hi i) hg, ContDiffBump.integral_normed]
    simp
  have hlim : Tendsto (fun i => ∫ x, min (moll i g x) (g x)) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun i => ((hm i).inf hg).aestronglyMeasurable) hg ?_ ?_
    swap
    · filter_upwards [moll_ae hg.locallyIntegrable] with x hx
      simpa using hx.min (tendsto_const_nhds (x := g x))
    · intro i
      refine ae_of_all _ fun x => ?_
      have hpos : 0 ≤ moll i g x := by
        rw [moll_eq]
        exact integral_nonneg fun y => mul_nonneg ((bump n i).nonneg_normed _) (hn y)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hpos (hn x))]
      exact min_le_right _ _
  have eq (i : ℕ) : eLpNorm (moll i g - g) 1 volume =
      ENNReal.ofReal ((∫ x, g x) + (∫ x, g x) - 2 * ∫ x, min (moll i g x) (g x)) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ((hm i).sub hg)]
    conv_rhs => arg 1; lhs; lhs; rw [← he i]
    rw [← integral_add (hm i) hg, ← integral_const_mul,
      ← integral_sub (f := fun x => moll i g x + g x) (g := fun x => 2 * min (moll i g x) (g x)) ((hm i).add hg) (((hm i).inf hg).const_mul 2)]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rcases le_total (moll i g x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [eq]
  have ht := (tendsto_const_nhds (x := (∫ x, g x) + (∫ x, g x))).sub (hlim.const_mul 2)
  simpa [two_mul] using (ENNReal.tendsto_ofReal ht)


/-- Extract a subsequence bounded by one Lp function using Jensen's inequality
and convergence in L1 of the mollified p-th powers. -/
lemma moll_dom (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∃ M : E n → ℝ, MemLp M p volume ∧
      ∀ᵐ x, ∀ i, ‖moll (r (s i)) f x‖ ≤ M x := by
  have hp0 : p ≠ 0 := by positivity
  have hpr := ENNReal.toReal_pos hp0 ht
  let g := fun x => ‖f x‖ ^ p.toReal
  have hg : Integrable g volume := hf.integrable_norm_rpow hp0 ht
  obtain ⟨hi, hlim⟩ := moll_L1 hg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  have ex (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ eLpNorm (moll (r j) g - g) 1 volume < δ i :=
    ((eventually_ge_atTop i).and ((hlim.comp hr).eventually (gt_mem_nhds (hδ i)))).exists
  choose s hs he using ex
  let a := fun i => moll (r (s i)) g - g
  have ha : ∀ i, AEStronglyMeasurable (a i) volume :=
    fun i => ((hi _).sub hg).aestronglyMeasurable
  have hb : ∑' i, eLpNorm (a i) 1 volume ≠ ⊤ :=
    ne_of_lt ((ENNReal.tsum_le_tsum (fun i => (he i).le)).trans_lt hsum)
  let G := fun x => g x + ∑' i, ‖a i x‖
  have hG : MemLp G 1 volume := (memLp_one_iff_integrable.mpr hg).add
    (sum_bound le_rfl ha hb).1
  let M := fun x => ‖G x‖ ^ p.toReal⁻¹
  have hM : MemLp M p volume := by
    have hm : AEStronglyMeasurable M volume :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hpr.le)).comp_aestronglyMeasurable
        hG.aestronglyMeasurable.norm
    apply (memLp_norm_rpow_iff hm hp0 ht (p := p)).mp
    rw [ENNReal.div_self hp0 ht]
    have eq : (fun x => ‖M x‖ ^ p.toReal) = fun x => ‖G x‖ := by
      funext x
      simp only [M, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hpr.ne', Real.rpow_one]
    rw [eq]
    exact hG.norm
  refine ⟨s, tendsto_atTop_mono hs tendsto_id, M, hM, ?_⟩
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl ha hb] with x hx
  intro i
  have hle := hx.le_tsum i (fun j _ => norm_nonneg _)
  have haux : moll (r (s i)) g x ≤ G x := by
    have ht' : moll (r (s i)) g x - g x ≤ ‖a i x‖ := le_abs_self _
    exact sub_le_iff_le_add'.mp (ht'.trans hle)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    ((moll_jensen hp ht hf (r (s i)) x).trans (haux.trans (le_abs_self _))) (inv_nonneg.mpr hpr.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpr.ne', Real.rpow_one] at h
end


abbrev Dual (n : ℕ) := E n →L[ℝ] ℝ

lemma eval_mem {μ : Measure (E n)} (hD : MemLp D p μ) (v : E n) :
    MemLp (fun x => D x v) p μ := by
  exact (hD.norm.mul_const ‖v‖).of_le
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable hD.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      simpa using (D x).le_opNorm v)

lemma test_der {φ : E n → ℝ} {S : Set (E n)} (h : IsTest S φ) (v : E n) :
    Continuous (fun x => fderiv ℝ φ x v) ∧ HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  ⟨(h.1.continuous_fderiv (by simp)).clm_apply continuous_const,
    (h.2.1.fderiv ℝ).comp_left (g := fun f : Dual n => f v) rfl⟩

lemma weak_smooth (h : ContDiff ℝ 1 u)
    {φ : E n → ℝ} (hφ : IsTest Set.univ φ) (v : E n) :
    (∫ x, u x * fderiv ℝ φ x v) = -(∫ x, fderiv ℝ u x v * φ x) := by
  have hd : Continuous (fun x => fderiv ℝ u x v) :=
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨hc, hs⟩ := test_der hφ v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hd.mul hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.1.mul_left))
    ((h.continuous.mul hc).integrable_of_hasCompactSupport hs.mul_left)
    ((h.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => h.differentiable one_ne_zero x) (fun x _ => hφ.1.differentiable (by simp) x)

lemma w_limit (hp : 1 ≤ p) {f : ℕ → E n → ℝ} {d : ℕ → E n → Dual n}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hd : ∀ i, AEStronglyMeasurable (d i) volume)
    (hw : ∀ i φ, IsTest Set.univ φ → ∀ v : E n,
      (∫ x, f i x * fderiv ℝ φ x v) = -(∫ x, d i x v * φ x))
    {M N : E n → ℝ} (hm : MemLp M p volume) (hn : MemLp N p volume)
    (h : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => d i x) atTop (𝓝 (D x)) ∧
      ∀ i, ‖f i x‖ ≤ M x ∧ ‖d i x‖ ≤ N x) :
    InW1p p Set.univ u D := by
  rw [InW1p, Measure.restrict_univ]
  refine ⟨hm.of_le (aestronglyMeasurable_of_tendsto_ae _ hf (h.mono fun _ hx => hx.1)) ?_,
    hn.of_le (aestronglyMeasurable_of_tendsto_ae _ hd (h.mono fun _ hx => hx.2.1)) ?_, ?_⟩
  · filter_upwards [h] with x hx
    exact le_of_tendsto hx.1.norm (Eventually.of_forall fun i =>
      (hx.2.2 i).1.trans (le_abs_self _))
  · filter_upwards [h] with x hx
    exact le_of_tendsto hx.2.1.norm (Eventually.of_forall fun i =>
      (hx.2.2 i).2.trans (le_abs_self _))
  intro φ hφ v
  obtain ⟨hc, hs⟩ := test_der hφ v
  have h1 : Tendsto (fun i => ∫ x, f i x * fderiv ℝ φ x v) atTop
      (𝓝 (∫ x, u x * fderiv ℝ φ x v)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M x * ‖fderiv ℝ φ x v‖)
      (fun i => (hf i).mul hc.aestronglyMeasurable)
      ((hm.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hc.norm hs.norm) ?_ ?_
    · intro i
      filter_upwards [h] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx.2.2 i).1 (norm_nonneg _)
    · filter_upwards [h] with x hx
      exact hx.1.mul_const _
  have h2 : Tendsto (fun i => ∫ x, d i x v * φ x) atTop
      (𝓝 (∫ x, D x v * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => N x * ‖v‖ * ‖φ x‖)
      (fun i => ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable (hd i)).mul hφ.1.continuous.aestronglyMeasurable)
      (((hn.mul_const ‖v‖).locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
        hφ.1.continuous.norm hφ.2.1.norm) ?_ ?_
    · intro i
      filter_upwards [h] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (((d i x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hx.2.2 i).2 (norm_nonneg _))) (norm_nonneg _)
    · filter_upwards [h] with x hx
      exact (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hx.2.1).mul_const _
  simp_rw [fun i => hw i φ hφ v] at h1
  exact tendsto_nhds_unique h1 h2.neg


noncomputable def prim (a : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, a t

lemma prim_bound {a : ℝ → ℝ} (ha : ∀ t, ‖a t‖ ≤ 1) (x : ℝ) : ‖prim a x‖ ≤ ‖x‖ := by
  simpa [prim] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (fun t _ => ha t)

lemma w_chain (hp : 1 ≤ p) (ht : p ≠ ⊤) (hw : InW1p p Set.univ u D)
    {a : ℝ → ℝ} (ha : Continuous a) (hb : ∀ t, ‖a t‖ ≤ 1) :
    InW1p p Set.univ (fun x => prim a (u x)) (fun x => a (u x) • D x) := by
  have hd (t : ℝ) : HasDerivAt (prim a) (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hc : ContDiff ℝ 1 (prim a) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, (show deriv (prim a) = a from
      funext fun t => (hd t).deriv).symm ▸ ha⟩
  have hu : MemLp u p volume := by simpa using hw.1
  have hD : MemLp D p volume := by simpa using hw.2.1
  obtain ⟨r, hr, M, hm, hm'⟩ := moll_dom hp ht hu (r := id) tendsto_id
  obtain ⟨s, hs, N, hn, hn'⟩ := moll_dom hp ht hD hr
  let k := r ∘ s
  have hk : Tendsto k atTop atTop := hr.comp hs
  have hf (i : ℕ) := moll_smooth (hu.locallyIntegrable hp) (k i)
  have hg (i : ℕ) := moll_smooth (hD.locallyIntegrable hp) (k i)
  refine w_limit hp (f := fun i x => prim a (moll (k i) u x))
    (d := fun i x => a (moll (k i) u x) • moll (k i) D x)
    (fun i => (hc.continuous.comp (hf i).continuous).aestronglyMeasurable)
    (fun i => ((ha.comp (hf i).continuous).smul (hg i).continuous).aestronglyMeasurable)
    ?_ hm hn ?_
  · intro i φ hφ v
    have he (x : E n) : fderiv ℝ (prim a ∘ moll (k i) u) x =
        a (moll (k i) u x) • moll (k i) D x := by
      rw [((hd _).comp_hasFDerivAt x ((hf i).differentiable (by simp) x).hasFDerivAt).fderiv,
        moll_der hp hw]
    simpa only [he, Function.comp_apply] using weak_smooth
      (hc.comp ((hf i).of_le (by simp))) hφ v
  · filter_upwards [moll_ae (hu.locallyIntegrable hp), moll_ae (hD.locallyIntegrable hp),
      hm', hn'] with x hx hy hx' hy'
    exact ⟨(hc.continuous.tendsto _).comp (hx.comp hk),
      ((ha.tendsto _).comp (hx.comp hk)).smul (hy.comp hk), fun i =>
      ⟨(prim_bound hb _).trans (hx' (s i)), by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (hy' i)⟩⟩


lemma w_pos (hp : 1 ≤ p) (ht : p ≠ ⊤) (hw : InW1p p Set.univ u D) :
    InW1p p Set.univ (fun x => max (u x) 0) (fun x => if 0 < u x then D x else 0) := by
  let a (i : ℕ) (t : ℝ) := Real.smoothTransition (i * t)
  have ha (i : ℕ) : Continuous (a i) := Real.smoothTransition.continuous.comp
    (continuous_const.mul continuous_id)
  have hb (i : ℕ) (t : ℝ) : ‖a i t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have he (i : ℕ) {t : ℝ} (h : t ≤ 0) : a i t = 0 :=
    Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  have ht' (t : ℝ) (h : 0 < t) : Tendsto (fun i => a i t) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / t))] with i hi
    exact (Real.smoothTransition.one_of_one_le ((div_le_iff₀ h).mp hi)).symm
  have hlim (x : ℝ) : Tendsto (fun i => prim (a i) x) atTop (𝓝 (max x 0)) := by
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_right hx]
      apply tendsto_const_nhds.congr
      intro i
      rw [prim, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) (fun t h => he i h.2)]
      simp
    · simp only [prim, intervalIntegral.integral_of_le hx.le, max_eq_left hx.le]
      have h := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioc 0 x)) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        (fun i => (ha i).aestronglyMeasurable) (integrable_const _)
        (fun i => ae_of_all _ (hb i)) ((ae_restrict_mem measurableSet_Ioc).mono
          fun t h => ht' t h.1)
      simpa [Real.volume_real_Ioc_of_le hx.le] using h
  have H (i : ℕ) := w_chain hp ht hw (ha i) (hb i)
  simp only [InW1p, Measure.restrict_univ] at H hw
  refine w_limit hp (f := fun i x => prim (a i) (u x))
    (d := fun i x => a i (u x) • D x) (fun i => (H i).1.aestronglyMeasurable)
    (fun i => (H i).2.1.aestronglyMeasurable) (fun i => (H i).2.2)
    hw.1.norm hw.2.1.norm (ae_of_all _ fun x => ⟨hlim _, ?_, fun i => ⟨prim_bound (hb i) _, ?_⟩⟩)
  · split_ifs with hx
    · simpa using (ht' _ hx).smul (tendsto_const_nhds (x := D x))
    · simp [fun i => he i (not_lt.mp hx)]
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb i _)


variable {w : E n → ℝ} {B : E n → Dual n}

lemma w_sub (hp : 1 ≤ p) (hu : InW1p p Set.univ u D) (hw : InW1p p Set.univ w B) :
    InW1p p Set.univ (u - w) (D - B) := by
  simp only [InW1p, Measure.restrict_univ] at *
  refine ⟨hu.1.sub hw.1, hu.2.1.sub hw.2.1, ?_⟩
  intro φ hφ v
  obtain ⟨hc, hs⟩ := test_der hφ v
  simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => u x * fderiv ℝ φ x v) (g := fun x => w x * fderiv ℝ φ x v) ((hu.1.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hc hs)
    ((hw.1.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hc hs),
    integral_sub (f := fun x => D x v * φ x) (g := fun x => B x v * φ x) (((eval_mem hu.2.1 v).locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
      hφ.1.continuous hφ.2.1)
      (((eval_mem hw.2.1 v).locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
        hφ.1.continuous hφ.2.1)]
  simp only [smul_eq_mul, hu.2.2 φ hφ v, hw.2.2 φ hφ v]
  ring

lemma w_add (hp : 1 ≤ p) (hu : InW1p p Set.univ u D) (hw : InW1p p Set.univ w B) :
    InW1p p Set.univ (u + w) (D + B) := by
  have hz : InW1p p Set.univ (0 : E n → ℝ) (0 : E n → Dual n) := inW_zero _ _
  simpa using w_sub hp hu (w_sub hp hz hw)

lemma w_max (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : InW1p p Set.univ u D)
    (hw : InW1p p Set.univ w B) : InW1p p Set.univ (fun x => max (u x) (w x))
      (fun x => if w x < u x then D x else B x) := by
  have he := w_add hp (w_pos hp ht (w_sub hp hu hw)) hw
  have e : (fun x => max ((u-w) x) 0) + w = fun x => max (u x) (w x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, max_def, sub_nonpos]
    split <;> simp
  have e' : (fun x => if 0 < (u-w) x then (D-B) x else 0) + B =
      fun x => if w x < u x then D x else B x := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, sub_pos]
    split <;> simp
  rwa [e, e'] at he

lemma select_energy {F : Type} [NormedAddCommGroup F] (hp : 1 ≤ p) (ht : p ≠ ⊤)
    {f g k : E n → F} (hf : MemLp f p volume) (hg : MemLp g p volume)
    (hk : ∀ x, k x = f x ∨ k x = g x) :
    eLpNorm k p volume ^ p.toReal ≤ eLpNorm f p volume ^ p.toReal +
      eLpNorm g p volume ^ p.toReal := by
  have hp0 : p ≠ 0 := by positivity
  have hr := ENNReal.toReal_pos hp0 ht
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  rw [← lintegral_add_left' (hf.aestronglyMeasurable.enorm.pow_const _)]
  apply lintegral_mono
  intro x
  dsimp only
  rcases hk x with e | e
  · rw [e]; exact le_self_add
  · rw [e]; exact le_add_self

/-- Lattice step: for one admissible function for A and one for B, their pointwise
maximum is admissible for A ∪ B with energy at most the sum of the two energies. -/
theorem capacity_union_le_energy {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {A B V₁ V₂ : Set (E n)} {u₁ u₂ : E n → ℝ} {D₁ D₂ : E n → E n →L[ℝ] ℝ}
    (hW₁ : InW1p p Set.univ u₁ D₁) (hV₁ : IsOpen V₁) (hA : A ⊆ V₁)
    (h₁ : ∀ᵐ x ∂volume.restrict V₁, 1 ≤ u₁ x)
    (hW₂ : InW1p p Set.univ u₂ D₂) (hV₂ : IsOpen V₂) (hB : B ⊆ V₂)
    (h₂ : ∀ᵐ x ∂volume.restrict V₂, 1 ≤ u₂ x) :
    capacity p (A ∪ B) ≤
      (eLpNorm u₁ p volume ^ p.toReal + eLpNorm D₁ p volume ^ p.toReal) +
        (eLpNorm u₂ p volume ^ p.toReal + eLpNorm D₂ p volume ^ p.toReal) := by
  by_cases h12 : V₁ ⊆ V₂
  · exact (capacity_le_of_admissible hW₂ hV₂
      (Set.union_subset (hA.trans h12) hB) h₂).trans le_add_self
  by_cases h21 : V₂ ⊆ V₁
  · exact (capacity_le_of_admissible hW₁ hV₁
      (Set.union_subset hA (hB.trans h21)) h₁).trans le_self_add
  have hmax := w_max hp hpt hW₁ hW₂
  have had : ∀ᵐ x ∂volume.restrict (V₁ ∪ V₂), 1 ≤ max (u₁ x) (u₂ x) := by
    rw [ae_restrict_union_iff]
    exact ⟨h₁.mono fun _ hx => hx.trans (le_max_left _ _),
      h₂.mono fun _ hx => hx.trans (le_max_right _ _)⟩
  refine (capacity_le_of_admissible hmax (hV₁.union hV₂) (Set.union_subset_union hA hB) had).trans ?_
  rw [add_add_add_comm]
  simp only [InW1p, Measure.restrict_univ] at hW₁ hW₂
  refine add_le_add (select_energy hp hpt hW₁.1 hW₂.1 ?_)
    (select_energy hp hpt hW₁.2.1 hW₂.2.1 ?_)
  · intro x
    exact max_choice _ _
  · intro x
    split <;> simp

/-- Finite subadditivity of the Sobolev capacity. -/
theorem capacity_union_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (A B : Set (E n)) :
    capacity p (A ∪ B) ≤ capacity p A + capacity p B := by
  show capacity p (A ∪ B) ≤ sInf _ + sInf _
  rw [ENNReal.sInf_add]
  refine le_iInf₂ fun c₁ hc₁ => ?_
  rw [ENNReal.add_sInf]
  refine le_iInf₂ fun c₂ hc₂ => ?_
  obtain ⟨u₁, D₁, hW₁, ⟨V₁, hV₁, hA, h₁⟩, rfl⟩ := hc₁
  obtain ⟨u₂, D₂, hW₂, ⟨V₂, hV₂, hB, h₂⟩, rfl⟩ := hc₂
  exact capacity_union_le_energy hp hpt hW₁ hV₁ hA h₁ hW₂ hV₂ hB h₂


lemma w_sum (hp : 1 ≤ p) {f : ℕ → E n → ℝ} {d : ℕ → E n → Dual n}
    (hw : ∀ i, InW1p p Set.univ (f i) (d i))
    {δ : ℕ → ℝ≥0∞} (hs : ∑' i, δ i ≠ ⊤)
    (hb : ∀ i, eLpNorm (f i) p volume ≤ δ i ∧ eLpNorm (d i) p volume ≤ δ i) :
    InW1p p Set.univ (fun x => ∑' i, f i x) (fun x => ∑' i, d i x) ∧
    eLpNorm (fun x => ∑' i, f i x) p volume ≤ ∑' i, δ i ∧
    eLpNorm (fun x => ∑' i, d i x) p volume ≤ ∑' i, δ i ∧
    ∀ᵐ x, Summable (fun i => f i x) := by
  have hfin (s : Finset ℕ) : InW1p p Set.univ (∑ i ∈ s, f i) (∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact inW_zero _ _
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact w_add hp (hw i) ih
  simp only [InW1p, Measure.restrict_univ] at hw hfin
  have aux {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : ℕ → E n → F} (hg : ∀ i, MemLp (g i) p volume)
      (hle : ∀ i, eLpNorm (g i) p volume ≤ δ i) :
      MemLp (fun x => ∑' i, ‖g i x‖) p volume ∧
      eLpNorm (fun x => ∑' i, g i x) p volume ≤ ∑' i, δ i ∧
      ∀ᵐ x, Summable (fun i => g i x) ∧
        ∀ k : ℕ, ‖(∑ i ∈ Finset.range k, g i) x‖ ≤ ∑' i, ‖g i x‖ := by
    have ha := fun i => (hg i).aestronglyMeasurable
    have hle' := ENNReal.tsum_le_tsum hle
    have ht := (hle'.trans_lt (lt_top_iff_ne_top.mpr hs)).ne
    have he := summable_norm_of_tsum_eLpNorm_ne_top hp ha ht
    obtain ⟨h1,h2⟩ := sum_bound hp ha ht
    refine ⟨h1, (eLpNorm_mono_ae ?_).trans (h2.trans hle'), ?_⟩
    · filter_upwards [he] with x hx
      exact (norm_tsum_le_tsum_norm hx).trans (le_abs_self _)
    · filter_upwards [he] with x hx
      refine ⟨hx.of_norm, fun k => ?_⟩
      rw [Finset.sum_apply]
      exact (norm_sum_le _ _).trans (hx.sum_le_tsum _ (fun i _ => norm_nonneg _))
  obtain ⟨hm,hm',hmx⟩ := aux (fun i => (hw i).1) (fun i => (hb i).1)
  obtain ⟨hn,hn',hnx⟩ := aux (fun i => (hw i).2.1) (fun i => (hb i).2)
  refine ⟨w_limit hp (f := fun i => ∑ j ∈ Finset.range i, f j)
    (d := fun i => ∑ j ∈ Finset.range i, d j)
    (fun i => (hfin _).1.aestronglyMeasurable) (fun i => (hfin _).2.1.aestronglyMeasurable)
    (fun i => (hfin _).2.2) hm hn ?_, hm', hn', hmx.mono fun _ hx => hx.1⟩
  filter_upwards [hmx,hnx] with x hx hy
  simp only [Finset.sum_apply] at *
  exact ⟨hx.1.hasSum.tendsto_sum_nat, hy.1.hasSum.tendsto_sum_nat, fun i => ⟨hx.2 i, hy.2 i⟩⟩

def CapSmall (p : ℝ≥0∞) (A : Set (E n)) (δ : ℝ≥0∞) : Prop :=
  ∃ f d, InW1p p Set.univ f d ∧ eLpNorm f p volume ≤ δ ∧ eLpNorm d p volume ≤ δ ∧
    (∀ x, 0 ≤ f x) ∧ ∃ V, IsOpen V ∧ A ⊆ V ∧ ∀ᵐ x ∂volume.restrict V, 1 ≤ f x

lemma small_cap (hp : 1 ≤ p) (ht : p ≠ ⊤) {A : Set (E n)} {δ : ℝ≥0∞}
    (h : CapSmall p A δ) : capacity p A ≤ δ ^ p.toReal + δ ^ p.toReal := by
  obtain ⟨f,d,hw,hf,hd,_,V,hV,hA,ha⟩ := h
  exact (capacity_le_of_admissible hw hV hA ha).trans (add_le_add
    (ENNReal.rpow_le_rpow hf ENNReal.toReal_nonneg) (ENNReal.rpow_le_rpow hd ENNReal.toReal_nonneg))

lemma small_of_cap (hp : 1 ≤ p) (ht : p ≠ ⊤) {A : Set (E n)} {δ : ℝ≥0∞}
    (h : capacity p A < δ ^ p.toReal) : CapSmall p A δ := by
  have hr := ENNReal.toReal_pos (show p ≠ 0 by positivity) ht
  obtain ⟨c, ⟨f,d,hw,⟨V,hV,hA,ha⟩,rfl⟩,hc⟩ := sInf_lt_iff.mp h
  refine ⟨_, _, w_pos hp ht hw, (eLpNorm_mono (g := f) ?_).trans
    ((ENNReal.rpow_le_rpow_iff hr).mp (le_self_add.trans hc.le)),
    (eLpNorm_mono (g := d) ?_).trans ((ENNReal.rpow_le_rpow_iff hr).mp
      (le_add_self.trans hc.le)), fun x => le_max_right _ _, V,hV,hA,
      ha.mono fun _ hx => hx.trans (le_max_left _ _)⟩
  · intro x
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (f x) 0)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · intro x
    split <;> simp



variable {Ω : Set (E n)}

lemma w_smooth (p : ℝ≥0∞) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    InW1p p Set.univ u (fderiv ℝ u) := by
  rw [InW1p, Measure.restrict_univ]
  exact ⟨hu.continuous.memLp_of_hasCompactSupport hc,
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ),
    fun _ hφ v => weak_smooth (hu.of_le (by simp)) hφ v⟩

lemma w_restrict (hw : InW1p p Set.univ u D) (Ω : Set (E n)) : InW1p p Ω u D := by
  rw [InW1p, Measure.restrict_univ] at hw
  refine ⟨hw.1.restrict _, hw.2.1.restrict _, ?_⟩
  rintro φ ⟨hφ,hc,hs⟩ v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx (hs h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun h => hx (hs h))])]
  exact hw.2.2 _ ⟨hφ,hc,Set.subset_univ _⟩ v

lemma w_congr (hw : InW1p p Set.univ u D) (he : u =ᵐ[volume] w) :
    InW1p p Set.univ w D := by
  simp only [InW1p, Measure.restrict_univ] at *
  refine ⟨hw.1.ae_eq he,hw.2.1,fun φ hφ v => ?_⟩
  rw [← hw.2.2 φ hφ v]
  exact integral_congr_ae (he.mono fun x hx => congrArg (fun z : ℝ => z * fderiv ℝ φ x v) hx.symm)

lemma global_err (hΩ : IsOpen Ω) (h : ZeroExtensionProperty p Ω)
    (hw : InW1p p Set.univ u D)
    (hz : ∀ᵐ x, x ∉ Ω → u x = 0 ∧ D x = 0) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ φ, IsTest Ω φ ∧ eLpNorm (u-φ) p volume + eLpNorm (D-fderiv ℝ φ) p volume < ε := by
  have hi : u =ᵐ[volume] Ω.indicator u := by
    filter_upwards [hz] with x hx
    by_cases hm : x ∈ Ω
    · simp [hm]
    · simp [hm,(hx hm).1]
  obtain ⟨φ,hφ,hb⟩ := h _ _ (w_restrict hw Ω) ⟨D,w_congr hw hi⟩ _ he
  have heq {F : Type} [NormedAddCommGroup F] {g : E n → F} (hg : ∀ᵐ x, x ∉ Ω → g x = 0) :
      eLpNorm g p volume = eLpNorm g p (volume.restrict Ω) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]
    apply eLpNorm_congr_ae
    filter_upwards [hg] with x hx
    by_cases hm : x ∈ Ω
    · simp [hm]
    · simp [hm,hx hm]
  refine ⟨φ,hφ,?_⟩
  rw [heq (g := u-φ) ?_, heq (g := D-fderiv ℝ φ) ?_]
  · exact hb
  swap
  · filter_upwards [hz] with x hx
    intro h'
    simp [(hx h').1, image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport φ from fun h => h' (hφ.2.2 h))]
  · filter_upwards [hz] with x hx
    intro h'
    simp [(hx h').2, fderiv_of_notMem_tsupport ℝ
      (show x ∉ tsupport φ from fun h => h' (hφ.2.2 h))]

lemma cap_error (hp : 1 ≤ p) (ht : p ≠ ⊤) (hΩ : IsOpen Ω)
    (h : ZeroExtensionProperty p Ω) {V U : Set (E n)} (hV : IsOpen V)
    (h0 : volume (U \ Ω) = 0) (hw : InW1p p Set.univ u D)
    (hn : ∀ x, 0 ≤ u x) (hv : ∀ᵐ x ∂volume.restrict V, 1 ≤ u x)
    {g : E n → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hle : ∀ x, g x ≤ 1) (hs : Function.support g ⊆ U ∪ V)
    {T : Set (E n)} (ho : IsOpen T) (hg1 : ∀ x ∈ T, g x = 1)
    {ε : ℝ≥0∞} (he : 0 < ε) : ∃ f d, InW1p p Set.univ f d ∧ eLpNorm f p volume ≤ ε ∧ eLpNorm d p volume ≤ ε ∧
      (∀ x, 0 ≤ f x) ∧ ∃ S, IsOpen S ∧ T \ Ω ⊆ S ∧ ∀ x ∈ S, 1 ≤ f x + u x := by
  have hw' := w_pos hp ht (w_sub hp (w_smooth p hg hc) hw)
  have hz : ∀ᵐ x, x ∉ Ω → (g-u) x ≤ 0 := by
    filter_upwards [(ae_restrict_iff' hV.measurableSet).mp hv,
      (show ∀ᵐ x, x ∉ U \ Ω from by rw [ae_iff]; simp only [not_not]; exact h0 :
        ∀ᵐ x, x ∉ U \ Ω)] with x hx hy
    intro hxΩ
    rw [Pi.sub_apply, sub_nonpos]
    by_cases h' : g x = 0
    · rw [h']; exact hn x
    exact (hle x).trans (hx ((hs h').resolve_left fun h => hy ⟨h,hxΩ⟩))
  obtain ⟨φ,hφ,hb⟩ := global_err hΩ h hw' (by
    filter_upwards [hz] with x hx
    intro h'
    exact ⟨max_eq_right (hx h'),if_neg (not_lt.mpr (hx h'))⟩) he
  have he' := w_sub hp hw' (w_smooth p hφ.1 hφ.2.1)
  refine ⟨_,_,w_pos hp ht he', (eLpNorm_mono ?_).trans (le_self_add.trans hb.le),
    (eLpNorm_mono ?_).trans (le_add_self.trans hb.le),fun _ => le_max_right _ _,
    T ∩ (tsupport φ)ᶜ, ho.inter (isClosed_tsupport _).isOpen_compl,
    fun x hx => ⟨hx.1, fun ht => hx.2 (hφ.2.2 ht)⟩, ?_⟩
  · intro x
    exact (show ∀ t : ℝ, ‖max t 0‖ ≤ ‖t‖ from fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)) _
  · intro x
    split <;> simp
  · intro x hx
    simp only [Pi.sub_apply,hg1 x hx.1,image_eq_zero_of_notMem_tsupport hx.2,sub_zero]
    exact sub_le_iff_le_add.mp ((le_max_left _ _).trans (le_max_left _ _))


lemma cap_all_small (hp : 1 ≤ p) (ht : p ≠ ⊤) {A : Set (E n)}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → CapSmall p A ε) : capacity p A = 0 := by
  have hr := ENNReal.toReal_pos (show p ≠ 0 by positivity) ht
  by_contra hc
  obtain ⟨δ,hδ,hlt⟩ := exists_between (pos_iff_ne_zero.mpr hc)
  have h' := small_cap hp ht (h ((δ/2)^p.toReal⁻¹)
    (ENNReal.rpow_pos_of_nonneg (ENNReal.half_pos hδ.ne') (inv_nonneg.mpr hr.le)))
  rw [ENNReal.rpow_inv_rpow hr.ne', ENNReal.add_halves] at h'
  exact hlt.not_ge h'

lemma forward_aux (hp : 1 ≤ p) (ht : p ≠ ⊤) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ZeroExtensionProperty p Ω) {U : Set (E n)} (hU : QuasiOpen p U)
    (h0 : volume (U \ Ω) = 0) : capacity p (U ∩ frontier Ω) = 0 := by
  apply cap_all_small hp ht
  intro ε hε
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨V,hV,hcap,ho⟩ := hU _ (ENNReal.rpow_pos_of_nonneg hhalf
    (ENNReal.toReal_nonneg (a := p)))
  obtain ⟨f,d,hw,hf,hd,hn,W,hW,hVW,ha⟩ := small_of_cap hp ht hcap
  have hv := ae_restrict_of_ae_restrict_of_subset hVW ha
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : E n)).mp hb.closure
  obtain ⟨b,hs,hb',hr⟩ := (ho.inter (Metric.isOpen_ball (x := 0) (ε := R))).exists_contDiff_support_eq (n := ⊤)
  let T := fun i : ℕ => {x | 1 < (i : ℝ) * b x}
  let g := fun (i : ℕ) x => Real.smoothTransition ((i : ℝ) * b x)
  have hg (i : ℕ) : ContDiff ℝ ∞ (g i) := Real.smoothTransition.contDiff.comp (contDiff_const.mul hb')
  have hsub (i : ℕ) : Function.support (g i) ⊆ (U ∪ V) ∩ Metric.ball 0 R := by
    intro x hx
    rw [← hs]
    intro hz
    exact hx (Real.smoothTransition.zero_of_nonpos (by rw [show b x = 0 from hz,mul_zero]))
  obtain ⟨δ,hδ,hδs⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
  have he (i : ℕ) := cap_error hp ht hΩ h hV h0 hw hn hv (hg i)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (fun x hx => Metric.ball_subset_closedBall (hsub i hx).2))
    (fun _ => Real.smoothTransition.le_one _) (fun x hx => (hsub i hx).1)
    (show IsOpen (T i) from isOpen_lt continuous_const (continuous_const.mul hb'.continuous))
    (fun x hx => Real.smoothTransition.one_of_one_le (le_of_lt hx)) (hδ i)
  choose a A ha' h1 h2 h3 S hS hT h4 using he
  obtain ⟨hsum,h5,h6,h7⟩ := w_sum hp ha' (hδs.trans_le le_top).ne (fun i => ⟨h1 i,h2 i⟩)
  have htot := w_add hp hsum hw
  simp only [InW1p,Measure.restrict_univ] at hsum hw
  refine ⟨_,_,htot,
    (eLpNorm_add_le hsum.1.1 hw.1.1 hp).trans ((add_le_add (h5.trans hδs.le) hf).trans_eq
      (ENNReal.add_halves ε)),
    (eLpNorm_add_le hsum.2.1.1 hw.2.1.1 hp).trans ((add_le_add (h6.trans hδs.le) hd).trans_eq
      (ENNReal.add_halves ε)),fun x => add_nonneg (tsum_nonneg fun i => h3 i x) (hn x),
    ⋃ i, S i, isOpen_iUnion hS, ?_, ?_⟩
  · rintro x ⟨hx,hfx⟩
    rw [hΩ.frontier_eq] at hfx
    have hbx : b x ≠ 0 := show x ∈ Function.support b from hs.symm ▸
      (show x ∈ (U ∪ V) ∩ Metric.ball 0 R from ⟨Or.inl hx,hR hfx.1⟩)
    have hp' : 0 < b x := lt_of_le_of_ne (hr ⟨x,rfl⟩).1 (Ne.symm hbx)
    obtain ⟨i,hi⟩ := exists_nat_gt (1 / b x)
    exact Set.mem_iUnion.mpr ⟨i,hT i ⟨(div_lt_iff₀ hp').mp hi,hfx.2⟩⟩
  · rw [ae_restrict_iUnion_iff]
    intro i
    filter_upwards [ae_restrict_mem (hS i).measurableSet,ae_restrict_of_ae h7] with x hx hx'
    exact (h4 i x hx).trans (add_le_add_left (hx'.le_tsum i (fun j _ => h3 j x)) _)

/-- The genuinely hard boundary piece: under the zero extension property, the part
of a quasiopen set lying on the boundary and outside Ω has zero capacity. -/
theorem capacity_boundary_piece {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ZeroExtensionProperty p Ω) {U : Set (E n)} (hU : QuasiOpen p U)
    (h0 : volume (U \ Ω) = 0) : capacity p (U ∩ frontier Ω) = 0 := by
  exact forward_aux hp hpt hΩ hb h hU h0

/-- Forward implication for finite p and nonempty Ω (positivity sets of Sobolev functions). -/
theorem finite_forward_nonempty {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (h : ZeroExtensionProperty p Ω) :
    ∀ U : Set (E n), QuasiOpen p U → volume (U \ Ω) = 0 → capacity p (U \ Ω) = 0 := by
  intro U hU h0
  have hout : capacity p (U ∩ (closure Ω)ᶜ) = 0 := by
    refine capacity_null_quasiOpen (quasiOpen_inter_open hU isClosed_closure.isOpen_compl) ?_
    refine measure_mono_null (fun x (hx : x ∈ U ∩ (closure Ω)ᶜ) =>
      (⟨hx.1, fun hxΩ => hx.2 (subset_closure hxΩ)⟩ : x ∈ U \ Ω)) h0
  have hsplit : U \ Ω ⊆ (U ∩ (closure Ω)ᶜ) ∪ (U ∩ frontier Ω) := by
    rintro x ⟨hxU, hxΩ⟩
    by_cases hcl : x ∈ closure Ω
    · right
      refine ⟨hxU, ?_⟩
      rw [hΩ.frontier_eq]
      exact ⟨hcl, hxΩ⟩
    · exact Or.inl ⟨hxU, hcl⟩
  refine le_antisymm ?_ bot_le
  calc capacity p (U \ Ω) ≤ capacity p ((U ∩ (closure Ω)ᶜ) ∪ (U ∩ frontier Ω)) :=
        capacity_mono hsplit
    _ ≤ capacity p (U ∩ (closure Ω)ᶜ) + capacity p (U ∩ frontier Ω) :=
        capacity_union_le hp hpt _ _
    _ = 0 := by rw [hout, capacity_boundary_piece hn hp hpt hΩ hb h hU h0, add_zero]

theorem finite_forward {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ZeroExtensionProperty p Ω) :
    ∀ U : Set (E n), QuasiOpen p U → volume (U \ Ω) = 0 → capacity p (U \ Ω) = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · intro U hU h0
    rw [Set.diff_empty] at h0 ⊢
    exact capacity_null_quasiOpen hU h0
  · exact finite_forward_nonempty hn p hp hpt Ω hΩ hb hne h


lemma lp_dct {F : Type} [NormedAddCommGroup F] {f : ℕ → E n → F} {g : E n → F}
    (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hg : MemLp g p volume) {M : E n → ℝ} (hm : MemLp M p volume)
    (h : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)) ∧ ∀ i, ‖f i x‖ ≤ M x) :
    Tendsto (fun i => eLpNorm (f i - g) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := by positivity
  have hr := ENNReal.toReal_pos hp0 ht
  have hm' := hm.norm.add hg.norm
  have H : Tendsto (fun i => ∫⁻ x, ‖(f i - g) x‖ₑ ^ p.toReal) atTop (𝓝 (∫⁻ _ : E n, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖‖M x‖ + ‖g x‖‖ₑ ^ p.toReal)
      (fun i => ((hf i).sub hg.1).enorm.pow_const _) ?_
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ht hm'.2).ne ?_
    · intro i
      filter_upwards [h] with x hx
      refine ENNReal.rpow_le_rpow ?_ hr.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
        ((add_le_add ((hx.2 i).trans (le_abs_self _)) le_rfl).trans (le_abs_self _)))
    · filter_upwards [h] with x hx
      have h' := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp
        (hx.1.sub_const (g x)).enorm
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using h'
  have H' := (ENNReal.continuous_rpow_const (y := 1/p.toReal)).continuousAt.tendsto.comp H
  simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht, Function.comp_def,
    ENNReal.zero_rpow_of_pos (show 0 < p.toReal⁻¹ by positivity)] using H'

lemma smooth_seq (hp : 1 ≤ p) (ht : p ≠ ⊤) (hw : InW1p p Set.univ u D) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun i => eLpNorm (moll (k i) u - u) p volume +
      eLpNorm (moll (k i) D - D) p volume) atTop (𝓝 0) := by
  have hu : MemLp u p volume := by simpa using hw.1
  have hD : MemLp D p volume := by simpa using hw.2.1
  obtain ⟨r, hr, M, hm, hm'⟩ := moll_dom hp ht hu (r := id) tendsto_id
  obtain ⟨s, hs, N, hn, hn'⟩ := moll_dom hp ht hD hr
  let k := r ∘ s
  have hk : Tendsto k atTop atTop := hr.comp hs
  have h1 := lp_dct hp ht (fun i => (moll_smooth (hu.locallyIntegrable hp) (k i)).continuous.aestronglyMeasurable)
    hu hm (by
      filter_upwards [moll_ae (hu.locallyIntegrable hp), hm'] with x hx hy
      exact ⟨hx.comp hk, fun i => hy (s i)⟩)
  have h2 := lp_dct hp ht (fun i => (moll_smooth (hD.locallyIntegrable hp) (k i)).continuous.aestronglyMeasurable)
    hD hn (by
      filter_upwards [moll_ae (hD.locallyIntegrable hp), hn'] with x hx hy
      exact ⟨hx.comp hk, hy⟩)
  exact ⟨k,hk,by simpa using h1.add h2⟩

lemma moll_test (hp : 1 ≤ p) (hw : InW1p p Set.univ u D)
    (hΩ : IsOpen Ω) {K : Set (E n)} (hc : IsCompact K) (hk : K ⊆ Ω)
    (hz : ∀ᵐ x, x ∉ K → u x = 0) : ∀ᶠ i in atTop, IsTest Ω (moll i u) := by
  have hu : MemLp u p volume := by simpa using hw.1
  obtain ⟨δ,hδ,hs⟩ := hc.exists_thickening_subset_open hΩ hk
  have hlim : Tendsto (fun i => (bump n i).rOut) atTop (𝓝 0) := by
    change Tendsto (fun i : ℕ => 2 * (i + 1 : ℝ)⁻¹) atTop (𝓝 0)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (show Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop from
        tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hδ))] with i hi
  have hsub : Function.support (moll i u) ⊆ Metric.thickening (δ/2) K := by
    intro x hx
    by_contra h
    apply hx
    rw [moll_eq]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with y hy
    by_cases hm : y ∈ K
    · have he : (bump n i).normed volume (x-y) = 0 := by
        by_contra hne
        have hmem : x-y ∈ Function.support ((bump n i).normed volume) := hne
        rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at hmem
        exact h (Metric.mem_thickening_iff.mpr ⟨y,hm,hmem.trans hi⟩)
      simp [he]
    · simp [hy hm]
  refine ⟨moll_smooth (hu.locallyIntegrable hp) i, ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact
      (show Bornology.IsBounded (Metric.thickening (δ/2) K) from hc.isBounded.thickening).isCompact_closure (hsub.trans subset_closure)
  · exact (closure_mono hsub).trans ((Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hs))


lemma w_scale (c : ℝ) (hw : InW1p p Set.univ u D) :
    InW1p p Set.univ (c • u) (c • D) := by
  simp only [InW1p, Measure.restrict_univ] at *
  refine ⟨hw.1.const_smul _,hw.2.1.const_smul _,fun φ hφ v => ?_⟩
  simp only [Pi.smul_apply,smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
    hw.2.2 φ hφ v,mul_neg]

lemma w_neg (hp : 1 ≤ p) (hw : InW1p p Set.univ u D) : InW1p p Set.univ (-u) (-D) := by
  have hz : InW1p p Set.univ (0 : E n → ℝ) (0 : E n → Dual n) := inW_zero _ _
  simpa using w_sub hp hz hw

lemma w_abs (hp : 1 ≤ p) (ht : p ≠ ⊤) (hw : InW1p p Set.univ u D) :
    ∃ d, InW1p p Set.univ (fun x => |u x|) d ∧ eLpNorm d p volume ≤ eLpNorm D p volume := by
  have h := w_max hp ht hw (w_neg hp hw)
  simp only [Pi.neg_apply, ← abs_eq_max_neg] at h
  refine ⟨_,h,eLpNorm_mono (fun x => ?_)⟩
  split <;> simp

lemma whole_w (hp : 1 ≤ p) (ht : p ≠ ⊤) (hw : InW1p p Set.univ u D) (i : ℕ) :
    InW1p p Set.univ (moll i u) (moll i D) := by
  have aux {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : E n → F} (hf : MemLp f p volume) (ht : p ≠ ⊤) : MemLp (moll i f) p volume := by
    have hp0 : p ≠ 0 := by positivity
    apply (memLp_norm_rpow_iff (moll_smooth (hf.locallyIntegrable hp) i).continuous.aestronglyMeasurable
      hp0 ht (p := p)).mp
    rw [ENNReal.div_self hp0 ht, memLp_one_iff_integrable]
    have h' := (moll_L1 (hf.integrable_norm_rpow hp0 ht)
      (fun x => Real.rpow_nonneg (norm_nonneg _) _)).1 i
    refine h'.mono' ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp
      (moll_smooth (hf.locallyIntegrable hp) i).continuous.norm).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact moll_jensen hp ht hf i x
  have hu : MemLp u p volume := by simpa using hw.1
  have hd : MemLp D p volume := by simpa using hw.2.1
  rw [InW1p, Measure.restrict_univ]
  refine ⟨aux hu ht,aux hd ht,fun φ hφ v => ?_⟩
  simpa only [moll_der hp hw] using weak_smooth
    ((moll_smooth (hu.locallyIntegrable hp) i).of_le (by simp)) hφ v

noncomputable def rate (i : ℕ) : ℝ := (i : ℝ) + 1
lemma rate_pos (i : ℕ) : 0 < rate i := by unfold rate; positivity
lemma rate_lim : Tendsto (fun i => (rate i)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun i : ℕ => show (i : ℝ) ≤ rate i from le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- Select smooth approximations whose errors, even after multiplication by the
index plus one, have summable Sobolev norms. -/
lemma fast_seq (hp : 1 ≤ p) (ht : p ≠ ⊤) (hw : InW1p p Set.univ u D) :
    ∃ (f : ℕ → E n → ℝ) (d : ℕ → E n → Dual n) (δ : ℕ → ℝ≥0∞),
      (∀ i, Continuous (f i)) ∧ (∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u x))) ∧
      ∑' i, δ i ≠ ⊤ ∧ ∀ i,
        InW1p p Set.univ (fun x => |rate i * (f i x - u x)|) (d i) ∧
        eLpNorm (fun x => |rate i * (f i x - u x)|) p volume ≤ δ i ∧ eLpNorm (d i) p volume ≤ δ i := by
  have hu : MemLp u p volume := by simpa using hw.1
  obtain ⟨r,hr,hlim⟩ := smooth_seq hp ht hw
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  have ex (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ ‖rate i‖ₑ *
      (eLpNorm (moll (r j) u - u) p volume + eLpNorm (moll (r j) D - D) p volume) < δ i := by
    have hl := ENNReal.Tendsto.const_mul (a := ‖rate i‖ₑ) hlim (Or.inr enorm_ne_top)
    rw [mul_zero] at hl
    exact ((eventually_ge_atTop i).and (hl.eventually (gt_mem_nhds (hδ i)))).exists
  choose s hle he using ex
  let k := r ∘ s
  have hk := hr.comp (tendsto_atTop_mono hle tendsto_id)
  have h (i : ℕ) := w_abs hp ht (w_scale (rate i) (w_sub hp (whole_w hp ht hw (k i)) hw))
  choose d hd hd' using h
  refine ⟨fun i => moll (k i) u,d,δ,fun i => (moll_smooth (hu.locallyIntegrable hp) _).continuous,
    (moll_ae (hu.locallyIntegrable hp)).mono (fun x hx => hx.comp hk), hs.ne,fun i =>
    ⟨hd i,?_,(hd' i).trans ((eLpNorm_const_smul_le (c := rate i) (f := moll (k i) D - D) (μ := volume) (p := p)).trans
      ((mul_le_mul_of_nonneg_left le_add_self bot_le).trans (he i).le))⟩⟩
  refine (eLpNorm_mono (g := rate i • (moll (k i) u - u)) (fun x => by simp)).trans
    ((eLpNorm_const_smul_le (c := rate i) (f := moll (k i) u - u) (μ := volume) (p := p)).trans ((mul_le_mul_of_nonneg_left le_self_add bot_le).trans (he i).le))


/-- Open exceptional set for uniform convergence of the approximations. -/
def Bad (f : ℕ → E n → ℝ) (i : ℕ) : Set (E n) :=
  {x | ∃ j ≥ i, ∃ k ≥ j, 2 * (rate j)⁻¹ < |f j x - f k x|}

def PosLim (f : ℕ → E n → ℝ) : Set (E n) :=
  {x | ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ f j x}

lemma bad_open {f : ℕ → E n → ℝ} (hf : ∀ i, Continuous (f i)) (i : ℕ) : IsOpen (Bad f i) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨j,hj,k,hk,h⟩
  exact Filter.mem_of_superset ((isOpen_lt continuous_const ((hf j).sub (hf k)).abs).mem_nhds h)
    fun y hy => ⟨j,hj,k,hk,hy⟩

lemma pos_out {f : ℕ → E n → ℝ} {x : E n} {i j : ℕ} (hx : x ∉ Bad f i)
    (hj : i ≤ j) (hg : 2 * (rate j)⁻¹ < f j x) : x ∈ PosLim f := by
  refine ⟨_,sub_pos.mpr hg, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  have h := le_of_not_gt (show ¬ 2 * (rate j)⁻¹ < |f j x - f k x| from
    fun h => hx ⟨j,hj,k,hk,h⟩)
  linarith [le_abs_self (f j x - f k x)]

lemma pos_open {f : ℕ → E n → ℝ} (hf : ∀ i, Continuous (f i)) (i : ℕ) :
    IsOpen (PosLim f ∪ Bad f i) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x (⟨c,hc,he⟩ | hx)
  · have hlim : Tendsto (fun j => 2 * (rate j)⁻¹) atTop (𝓝 0) := by
      simpa using rate_lim.const_mul 2
    obtain ⟨j, hj,hg,hl⟩ := ((eventually_ge_atTop i).and
      (he.and (hlim.eventually (gt_mem_nhds hc)))).exists
    refine Filter.mem_of_superset ((isOpen_lt continuous_const (hf j)).mem_nhds
      (lt_of_lt_of_le (show 2 * (rate j)⁻¹ < c from hl) hg)) fun y hy => ?_
    by_cases hm : y ∈ Bad f i
    · exact Or.inr hm
    exact Or.inl (pos_out hm hj hy)
  · exact Filter.mem_of_superset ((bad_open hf i).mem_nhds hx) Set.subset_union_right

lemma bad_small (hp : 1 ≤ p) (ht : p ≠ ⊤) {f : ℕ → E n → ℝ}
    (hf : ∀ i, Continuous (f i)) {d : ℕ → E n → Dual n} {δ : ℕ → ℝ≥0∞}
    (hs : ∑' i, δ i ≠ ⊤) (hw : ∀ i,
        InW1p p Set.univ (fun x => |rate i * (f i x - u x)|) (d i) ∧
        eLpNorm (fun x => |rate i * (f i x - u x)|) p volume ≤ δ i ∧ eLpNorm (d i) p volume ≤ δ i)
    {ε : ℝ≥0∞} (he : 0 < ε) : ∀ᶠ i in atTop, capacity p (Bad f i) < ε := by
  let t := fun i => ∑' k, δ (k+i)
  have hl : Tendsto t atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add δ hs
  have hr := ENNReal.toReal_pos (show p ≠ 0 by positivity) ht
  have hl' : Tendsto (fun i => t i ^ p.toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr] using
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp hl
  have hlim : Tendsto (fun i => t i ^ p.toReal + t i ^ p.toReal) atTop (𝓝 0) := by
    simpa using hl'.add hl'
  filter_upwards [hlim.eventually (gt_mem_nhds he), hl.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))] with i hi hi'
  refine lt_of_le_of_lt (small_cap hp ht (δ := t i) ?_) hi
  obtain ⟨hW,hu,hd,ha⟩ := w_sum hp (fun k => (hw (k+i)).1)
    (δ := fun k => δ (k+i)) (ne_of_lt hi') (fun k => (hw (k+i)).2)
  refine ⟨_,_,hW,hu,hd,fun x => tsum_nonneg fun k => abs_nonneg _,
    Bad f i,bad_open hf i,Set.Subset.rfl,?_⟩
  filter_upwards [ae_restrict_mem (bad_open hf i).measurableSet,ae_restrict_of_ae ha] with x hx hx'
  obtain ⟨j,hj,k,hk,hgt⟩ := hx
  by_contra! hlt
  have hle (l : ℕ) (hl : i ≤ l) : |f l x - u x| ≤ (rate l)⁻¹ := by
    have h := (hx'.le_tsum (l-i) (fun _ _ => abs_nonneg _)).trans hlt.le
    rw [Nat.sub_add_cancel hl,abs_mul, abs_of_pos (rate_pos l),mul_comm] at h
    rw [← one_div,le_div_iff₀ (rate_pos l)]
    exact h
  have hm : (rate k)⁻¹ ≤ (rate j)⁻¹ := by
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (rate_pos j)
    unfold rate; gcongr
  exact hgt.not_ge (abs_le.mpr (by
    constructor <;> linarith [(abs_le.mp (hle j hj)).1,(abs_le.mp (hle j hj)).2,
      (abs_le.mp (hle k (hj.trans hk))).1,(abs_le.mp (hle k (hj.trans hk))).2]))


def Criterion (p : ℝ≥0∞) (Ω : Set (E n)) :=
  ∀ U : Set (E n), QuasiOpen p U → volume (U \ Ω) = 0 → capacity p (U \ Ω) = 0

/-- Outside a compact subset of the domain, the extension is either small or
covered by a nonnegative Sobolev function of arbitrarily small norm. -/
lemma barrier (hp : 1 ≤ p) (ht : p ≠ ⊤) (hb : Bornology.IsBounded Ω)
    (h : Criterion p Ω) (hw : InW1p p Set.univ u D) (hz : ∀ x ∉ Ω, u x = 0)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (K : Set (E n)) (b : E n → ℝ) (d : E n → Dual n),
      IsCompact K ∧ K ⊆ Ω ∧ InW1p p Set.univ b d ∧ eLpNorm b p volume ≤ ε ∧
      eLpNorm d p volume ≤ ε ∧ (∀ x, 0 ≤ b x) ∧
      ∀ᵐ x, x ∉ K → u x ≤ c ∨ L ≤ b x := by
  obtain ⟨f,a,δ,hf,hl,hs,ha⟩ := fast_seq hp ht hw
  have hq : QuasiOpen p (PosLim f) := by
    intro η hη
    obtain ⟨i,hi⟩ := (bad_small hp ht hf hs ha hη).exists
    exact ⟨_,bad_open hf i,hi,pos_open hf i⟩
  have h0 : volume (PosLim f \ Ω) = 0 := by
    suffices H : ∀ᵐ x, x ∉ PosLim f \ Ω by
      rw [ae_iff] at H
      simp only [not_not] at H
      exact H
    filter_upwards [hl] with x hx
    rintro ⟨⟨r,hr,hr'⟩,hxΩ⟩
    exact hr.not_ge ((ge_of_tendsto hx hr').trans_eq (hz x hxΩ))
  obtain ⟨η,hη,hlt⟩ := ENNReal.exists_pos_mul_lt (a := ‖L‖ₑ) enorm_ne_top he.ne'
  rw [mul_comm] at hlt
  have hl' : Tendsto (fun j => 4 * (rate j)⁻¹) atTop (𝓝 0) := by
    simpa using rate_lim.const_mul 4
  obtain ⟨i,hi,hic⟩ := ((bad_small hp ht hf hs ha
    (ENNReal.rpow_pos_of_nonneg hη (ENNReal.toReal_nonneg (a := p)))).and
    (hl'.eventually (gt_mem_nhds hc))).exists
  have hcap := capacity_union_le hp ht (PosLim f \ Ω) (Bad f i)
  rw [h _ hq h0,zero_add] at hcap
  obtain ⟨b,d,hW,hb',hd,hn,V,hV,hsub,hv⟩ := small_of_cap hp ht (hcap.trans_lt hi)
  let K := closure Ω ∩ ({x | c / 2 ≤ f i x} ∩ Vᶜ)
  have hK : IsCompact K := hb.isCompact_closure.inter_right
    ((isClosed_le continuous_const (hf i)).inter hV.isClosed_compl)
  have hko : K ⊆ Ω := by
    rintro x ⟨_,hx,hx'⟩
    by_contra hxo
    have hgood : x ∉ Bad f i := fun h' => hx' (hsub (Or.inr h'))
    apply hx' (hsub (Or.inl ⟨pos_out hgood le_rfl ?_, hxo⟩))
    change c / 2 ≤ f i x at hx
    change 4 * (rate i)⁻¹ < c at hic
    linarith
  refine ⟨K,_,_,hK,hko,w_scale L hW,
    (eLpNorm_const_smul_le (f := b) (c := L) (p := p) (μ := volume)).trans ((mul_le_mul_of_nonneg_left hb' bot_le).trans hlt.le),
    (eLpNorm_const_smul_le (f := d) (c := L) (p := p) (μ := volume)).trans ((mul_le_mul_of_nonneg_left hd bot_le).trans hlt.le),
    fun x => mul_nonneg hL.le (hn x),?_⟩
  filter_upwards [hl,(ae_restrict_iff' hV.measurableSet).mp hv] with x hx hy
  intro hxK
  by_cases hxV : x ∈ V
  · exact Or.inr (le_mul_of_one_le_right hL.le (hy hxV))
  left
  by_cases hxΩ : x ∈ Ω
  · have hfi : f i x < c / 2 := lt_of_not_ge fun h' => hxK ⟨subset_closure hxΩ,h',hxV⟩
    have hgood : x ∉ Bad f i := fun h' => hxV (hsub (Or.inr h'))
    apply le_of_tendsto hx
    filter_upwards [eventually_ge_atTop i] with j hj
    have hle : |f i x - f j x| ≤ 2 * (rate i)⁻¹ :=
      le_of_not_gt (fun h' => hgood ⟨i,le_rfl,j,hj,h'⟩)
    change 4 * (rate i)⁻¹ < c at hic
    linarith [(abs_le.mp hle).1]
  · rw [hz x hxΩ]
    exact hc.le


lemma unique_grad (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    (h1 : InW1p p Ω u D) (h2 : InW1p p Set.univ (Ω.indicator u) B) :
    D =ᵐ[volume.restrict Ω] B := by
  have h3 := w_restrict h2 Ω
  have he (v : E n) : ∀ᵐ x ∂volume.restrict Ω, D x v = B x v := by
    have hd := (eval_mem h1.2.1 v).locallyIntegrable hp
    have hb := (eval_mem h3.2.1 v).locallyIntegrable hp
    have hz : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω → D x v - B x v = 0 := by
      apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hd.sub hb).locallyIntegrableOn Ω)
      intro φ hφ hc hs
      have hφ' : IsTest Ω φ := ⟨hφ,hc,hs⟩
      have heq : (∫ x in Ω, u x * fderiv ℝ φ x v) =
          ∫ x in Ω, Ω.indicator u x * fderiv ℝ φ x v := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        simp [hx]
      rw [h1.2.2 φ hφ' v,h3.2.2 φ hφ' v,neg_inj] at heq
      simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
      simp_rw [mul_comm (φ _) _]
      rw [integral_sub (f := fun x => D x v * φ x) (g := fun x => B x v * φ x)
        (hd.integrable_smul_right_of_hasCompactSupport hφ.continuous hc)
        (hb.integrable_smul_right_of_hasCompactSupport hφ.continuous hc), heq,sub_self]
    filter_upwards [hz,ae_restrict_mem hΩ.measurableSet] with x hx hx'
    exact sub_eq_zero.mp (hx hx')
  filter_upwards [ae_all_iff.mpr (fun i => he (TopologicalSpace.denseSeq (E n) i))] with x hx
  ext v
  exact congrFun ((TopologicalSpace.denseRange_denseSeq (E n)).equalizer (D x).continuous (B x).continuous (funext hx)) v

lemma plateau (p : ℝ≥0∞) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ (ψ : E n → ℝ) (P : E n → Dual n), InW1p p Set.univ ψ P ∧
      (∀ x, 0 ≤ ψ x) ∧ ∀ x ∈ Ω, ψ x = 1 ∧ P x = 0 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : E n)).mp hb
  let b : ContDiffBump (0 : E n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨b,_,w_smooth p b.contDiff b.hasCompactSupport,fun x => b.nonneg,?_⟩
  have he (x : E n) (hx : x ∈ Ω) : b x = 1 := by
    apply b.one_of_mem_closedBall
    exact (Metric.mem_ball.mp (hR hx)).le.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  intro x hx
  have heq : (b : E n → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he y hy
  exact ⟨he x hx, heq.fderiv_eq.trans (fderiv_const_apply _)⟩

lemma w_min (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : InW1p p Set.univ u D)
    (hw : InW1p p Set.univ w B) : InW1p p Set.univ (fun x => min (u x) (w x))
      (fun x => if u x < w x then D x else B x) := by
  have h := w_neg hp (w_max hp ht (w_neg hp hu) (w_neg hp hw))
  have e : -(fun x => max ((-u) x) ((-w) x)) = fun x => min (u x) (w x) := by
    funext x
    simp [max_def,min_def]
    split <;> grind
  have e' : -(fun x => if (-w) x < (-u) x then (-D) x else (-B) x) =
      fun x => if u x < w x then D x else B x := by
    funext x
    simp only [Pi.neg_apply, neg_lt_neg_iff]
    split <;> simp
  rwa [e,e'] at h


noncomputable def cut (u b : E n → ℝ) (i : ℕ) (x : E n) :=
  max (min (u x) (rate i) - (rate i)⁻¹ - b x) 0

noncomputable def cutD (u b : E n → ℝ) (D d : E n → Dual n) (i : ℕ) (x : E n) :=
  if 0 < min (u x) (rate i) - (rate i)⁻¹ - b x then
    (if u x < rate i then D x else 0) - d x else 0

lemma cut_w (hp : 1 ≤ p) (ht : p ≠ ⊤) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : InW1p p Set.univ u D) (hz : ∀ x ∉ Ω, u x = 0) {b : E n → ℝ} {d : E n → Dual n}
    (hW : InW1p p Set.univ b d) (hn : ∀ x, 0 ≤ b x) (i : ℕ) :
    InW1p p Set.univ (cut u b i) (cutD u b D d i) := by
  obtain ⟨ψ,P,hψ,hψn,hψo⟩ := plateau p hΩ hb
  let m := fun x => min (u x) ((rate i • ψ) x)
  let M := fun x => if u x < (rate i • ψ) x then D x else (rate i • P) x
  let q := m - (rate i)⁻¹ • ψ - b
  let Q := M - (rate i)⁻¹ • P - d
  have hq : InW1p p Set.univ q Q := w_sub hp
    (w_sub hp (w_min hp ht hw (w_scale (rate i) hψ)) (w_scale (rate i)⁻¹ hψ)) hW
  have he (x : E n) :
      (max (q x) 0 = cut u b i x) ∧ ((if 0 < q x then Q x else 0) = cutD u b D d i x) := by
    have hri := rate_pos i
    by_cases hx : x ∈ Ω
    · simp [q,Q,m,M,cut,cutD,(hψo x hx).1,(hψo x hx).2]
    have h1 : q x ≤ 0 := by
      simp only [q,m,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hz x hx]
      exact sub_nonpos.mpr ((sub_nonpos.mpr ((min_le_left _ _).trans
        (mul_nonneg (inv_nonneg.mpr hri.le) (hψn x)))).trans (hn x))
    have h2 : min (u x) (rate i) - (rate i)⁻¹ - b x ≤ 0 := by
      rw [hz x hx, min_eq_left hri.le]
      linarith [inv_pos.mpr hri, hn x]
    simp only [cut,cutD,max_eq_right h1,max_eq_right h2,if_neg (not_lt.mpr h1),
      if_neg (not_lt.mpr h2),and_self]
  have h' := w_pos hp ht hq
  rwa [show (fun x => max (q x) 0) = cut u b i from funext fun x => (he x).1,
    show (fun x => if 0 < q x then Q x else 0) = cutD u b D d i from funext fun x => (he x).2] at h'

lemma cut_lim (x : E n) {b : ℕ → E n → ℝ} {d : ℕ → E n → Dual n}
    (hn : ∀ i, 0 ≤ b i x) (hl : Tendsto (fun i => b i x) atTop (𝓝 0))
    (hd : Tendsto (fun i => d i x) atTop (𝓝 0)) :
    Tendsto (fun i => cut u (b i) i x) atTop (𝓝 (max (u x) 0)) ∧
    Tendsto (fun i => cutD u (b i) D (d i) i x) atTop (𝓝 (if 0 < u x then D x else 0)) := by
  have he : ∀ᶠ i in atTop, u x < rate i :=
    (tendsto_atTop_mono (fun i : ℕ => show (i : ℝ) ≤ rate i from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have hlim : Tendsto (fun i => min (u x) (rate i) - (rate i)⁻¹ - b i x) atTop (𝓝 (u x)) := by
    have hmin : Tendsto (fun i => min (u x) (rate i)) atTop (𝓝 (u x)) :=
      tendsto_const_nhds.congr' (he.mono fun i hi => (min_eq_left hi.le).symm)
    simpa using (hmin.sub rate_lim).sub hl
  refine ⟨hlim.max tendsto_const_nhds, ?_⟩
  by_cases hx : 0 < u x
  · rw [if_pos hx]
    have h : Tendsto (fun i => D x - d i x) atTop (𝓝 (D x)) := by
      simpa using (tendsto_const_nhds (x := D x)).sub hd
    apply h.congr'
    filter_upwards [he,hlim.eventually (lt_mem_nhds hx)] with i hi hi'
    rw [cutD,if_pos hi',if_pos hi]
  · rw [if_neg hx]
    apply tendsto_const_nhds.congr
    intro i
    have h : min (u x) (rate i) - (rate i)⁻¹ - b i x ≤ 0 := by
      linarith [not_lt.mp hx,min_le_left (u x) (rate i),inv_pos.mpr (rate_pos i),hn i]
    rw [cutD,if_neg (not_lt.mpr h)]


def CutApprox (p : ℝ≥0∞) (Ω : Set (E n)) (u : E n → ℝ) (D : E n → Dual n) :=
  ∃ (f : ℕ → E n → ℝ) (d : ℕ → E n → Dual n) (M N : E n → ℝ),
    MemLp M p volume ∧ MemLp N p volume ∧
    (∀ i, InW1p p Set.univ (f i) (d i) ∧ ∃ K : Set (E n),
      IsCompact K ∧ K ⊆ Ω ∧ ∀ᵐ x, x ∉ K → f i x = 0) ∧
    ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => d i x) atTop (𝓝 (D x)) ∧ ∀ i, ‖f i x‖ ≤ M x ∧ ‖d i x‖ ≤ N x

lemma cut_bounds (x : E n) (i : ℕ) {b : E n → ℝ} {d : E n → Dual n} (hn : 0 ≤ b x) :
    ‖cut u b i x‖ ≤ ‖u x‖ ∧ ‖cutD u b D d i x‖ ≤ ‖D x‖ + ‖d x‖ := by
  constructor
  · rw [cut,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply max_le _ (norm_nonneg _)
    exact (sub_le_self _ hn).trans ((sub_le_self _ (inv_pos.mpr (rate_pos i)).le).trans
      ((min_le_left _ _).trans (le_abs_self _)))
  · unfold cutD
    split
    · exact (norm_sub_le _ _).trans (add_le_add (by split <;> simp) le_rfl)
    · rw [norm_zero]; positivity

/-- Truncate at increasing heights and subtract the barrier before taking the
positive part. Summability gives a common bound for the derivatives. -/
lemma approx_pos (hp : 1 ≤ p) (ht : p ≠ ⊤) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : Criterion p Ω) (hw : InW1p p Set.univ u D) (hz : ∀ x ∉ Ω, u x = 0) :
    CutApprox p Ω (fun x => max (u x) 0) (fun x => if 0 < u x then D x else 0) := by
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  have hbar (i : ℕ) := barrier hp ht hb h hw hz (inv_pos.mpr (rate_pos i)) (rate_pos i) (hδ i)
  choose K b d hc hk hW hf hd hn ha using hbar
  have hme (i : ℕ) : MemLp (b i) p volume := by simpa using (hW i).1
  have hmd (i : ℕ) : MemLp (d i) p volume := by simpa using (hW i).2.1
  have hsf := ((ENNReal.tsum_le_tsum hf).trans_lt hs).ne
  have hsd := ((ENNReal.tsum_le_tsum hd).trans_lt hs).ne
  have hmf := summable_norm_of_tsum_eLpNorm_ne_top hp (fun i => (hme i).1) hsf
  have hmg := summable_norm_of_tsum_eLpNorm_ne_top hp (fun i => (hmd i).1) hsd
  have hu : MemLp u p volume := by simpa using hw.1
  have hD : MemLp D p volume := by simpa using hw.2.1
  have hsum := (sum_bound hp (fun i => (hmd i).1) hsd).1
  refine ⟨fun i => cut u (b i) i,fun i => cutD u (b i) D (d i) i,_,_,
    hu.norm,hD.norm.add hsum,fun i =>
      ⟨cut_w hp ht hΩ hb hw hz (hW i) (hn i) i,K i,hc i,hk i,?_⟩,?_⟩
  · filter_upwards [ha i] with x hx
    intro hx'
    apply max_eq_right
    rcases hx hx' with hx | hx
    · exact sub_nonpos.mpr ((sub_nonpos.mpr ((min_le_left _ _).trans hx)).trans (hn i x))
    · exact sub_nonpos.mpr ((sub_le_self _ (inv_pos.mpr (rate_pos i)).le).trans
        ((min_le_right _ _).trans hx))
  · filter_upwards [hmf,hmg] with x hx hy
    have hl := cut_lim (u := u) (D := D) (d := d) (b := b) x (fun i => hn i x)
      hx.of_norm.tendsto_atTop_zero hy.of_norm.tendsto_atTop_zero
    refine ⟨hl.1,hl.2,fun i => ?_⟩
    have h' := cut_bounds (u := u) (D := D) (d := d i) (b := b i) x i (hn i x)
    exact ⟨h'.1,h'.2.trans (add_le_add le_rfl (hy.le_tsum i (fun _ _ => norm_nonneg _)))⟩

lemma approx_sub (hp : 1 ≤ p) (h1 : CutApprox p Ω u D) (h2 : CutApprox p Ω w B) :
    CutApprox p Ω (u-w) (D-B) := by
  obtain ⟨f,d,M,N,hm,hn,hw,hx⟩ := h1
  obtain ⟨g,a,P,Q,hp',hq,hv,hy⟩ := h2
  refine ⟨fun i => f i - g i,fun i => d i - a i,_,_,hm.add hp',hn.add hq,?_,?_⟩
  · intro i
    obtain ⟨hw',K,hc,hK,hz⟩ := hw i
    obtain ⟨hv',L,hl,hL,hz'⟩ := hv i
    refine ⟨w_sub hp hw' hv', K ∪ L,hc.union hl,Set.union_subset hK hL,?_⟩
    filter_upwards [hz,hz'] with x h h'
    intro hkl
    simp [h (fun hk => hkl (Or.inl hk)),h' (fun hk => hkl (Or.inr hk))]
  · filter_upwards [hx,hy] with x hx hy
    exact ⟨hx.1.sub hy.1,hx.2.1.sub hy.2.1,fun i =>
      ⟨(norm_sub_le _ _).trans (add_le_add (hx.2.2 i).1 (hy.2.2 i).1),
       (norm_sub_le _ _).trans (add_le_add (hx.2.2 i).2 (hy.2.2 i).2)⟩⟩


lemma approx_test (hp : 1 ≤ p) (ht : p ≠ ⊤) (hΩ : IsOpen Ω)
    (hw : InW1p p Set.univ u D) (ha : CutApprox p Ω u D)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ φ, IsTest Ω φ ∧ eLpNorm (u-φ) p volume + eLpNorm (D-fderiv ℝ φ) p volume < ε := by
  obtain ⟨f,d,M,N,hm,hn,hf,hx⟩ := ha
  have hu : MemLp u p volume := by simpa using hw.1
  have hD : MemLp D p volume := by simpa using hw.2.1
  have hmf (i : ℕ) : MemLp (f i) p volume := by simpa using (hf i).1.1
  have hmd (i : ℕ) : MemLp (d i) p volume := by simpa using (hf i).1.2.1
  have h1 := lp_dct hp ht (fun i => (hmf i).1) hu hm (hx.mono fun x h =>
    ⟨h.1,fun i => (h.2.2 i).1⟩)
  have h2 := lp_dct hp ht (fun i => (hmd i).1) hD hn (hx.mono fun x h =>
    ⟨h.2.1,fun i => (h.2.2 i).2⟩)
  have hlim := h1.add h2
  rw [add_zero] at hlim
  obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.half_pos he.ne'))).exists
  obtain ⟨hw',K,hc,hK,hz⟩ := hf i
  obtain ⟨r,hr,hlim'⟩ := smooth_seq hp ht hw'
  obtain ⟨j,hj,hφ⟩ := ((hlim'.eventually (gt_mem_nhds (ENNReal.half_pos he.ne'))).and
    (hr.eventually (moll_test hp hw' hΩ hc hK hz))).exists
  refine ⟨moll (r j) (f i),hφ,?_⟩
  have heq : fderiv ℝ (moll (r j) (f i)) = moll (r j) (d i) := funext (moll_der hp hw' _)
  rw [heq]
  have hl {F : Type} [NormedAddCommGroup F] {a b c : E n → F}
      (ha : MemLp a p volume) (hb : MemLp b p volume) (hc : MemLp c p volume) :
      eLpNorm (a-c) p volume ≤ eLpNorm (b-a) p volume + eLpNorm (c-b) p volume := by
    rw [eLpNorm_sub_comm a c, ← sub_add_sub_cancel c b a,add_comm]
    exact eLpNorm_add_le (hb.sub ha).1 (hc.sub hb).1 hp
  have hwm := whole_w hp ht hw' (r j)
  rw [InW1p,Measure.restrict_univ] at hwm
  refine lt_of_le_of_lt (add_le_add (hl hu (hmf i) hwm.1) (hl hD (hmd i) hwm.2.1)) ?_
  rw [add_add_add_comm]
  exact (ENNReal.add_lt_add hi hj).trans_eq (ENNReal.add_halves ε)

lemma backward_all (hp : 1 ≤ p) (ht : p ≠ ⊤) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : Criterion p Ω) : ZeroExtensionProperty p Ω := by
  rintro u D hu ⟨G,hG⟩ ε he
  let f := Ω.indicator u
  have hz : ∀ x ∉ Ω, f x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have h1 := approx_pos hp ht hΩ hb h hG hz
  have h2 := approx_pos hp ht hΩ hb h (w_neg hp hG)
    (fun x hx => by change -f x = 0; rw [hz x hx,neg_zero])
  have ha := approx_sub hp h1 h2
  have hw := w_sub hp (w_pos hp ht hG) (w_pos hp ht (w_neg hp hG))
  have eq : (fun x => max (Ω.indicator u x) 0) - (fun x => max ((-Ω.indicator u) x) 0)
      = Ω.indicator u := by
    funext x
    simp only [Pi.sub_apply,Pi.neg_apply,max_def]
    split_ifs <;> linarith
  rw [eq] at ha hw
  obtain ⟨φ,hφ,hl⟩ := approx_test hp ht hΩ hw ha he
  have hd := unique_grad hp hΩ hu hw
  refine ⟨φ,hφ,lt_of_le_of_lt (add_le_add ?_ ?_) hl⟩
  · refine (eLpNorm_congr_ae ?_).le.trans (eLpNorm_restrict_le _ _ _ _)
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp [hx]
  · refine (eLpNorm_congr_ae ?_).le.trans (eLpNorm_restrict_le _ _ _ _)
    filter_upwards [hd] with x hx
    simp only [Pi.sub_apply,hx]

/-- Reverse implication for finite p and nonempty Ω (quasicontinuous representatives). -/
theorem finite_backward_nonempty {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (h : ∀ U : Set (E n), QuasiOpen p U → volume (U \ Ω) = 0 → capacity p (U \ Ω) = 0) :
    ZeroExtensionProperty p Ω := by
  exact backward_all hp hpt hΩ hb h

theorem finite_backward {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : ∀ U : Set (E n), QuasiOpen p U → volume (U \ Ω) = 0 → capacity p (U \ Ω) = 0) :
    ZeroExtensionProperty p Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact zep_empty p
  · exact finite_backward_nonempty hn p hp hpt Ω hΩ hb hne h

end OMA.P_mo_436850

theorem OMA.solution : type_of% @OMA.S_mo_436850.main := by
  intro n hn p hp Ω hΩ hb
  split_ifs with htop
  · subst htop
    constructor
    · intro h
      by_contra hne
      exact OMA.P_mo_436850.top_nonempty hn Ω hΩ (Set.nonempty_iff_ne_empty.mpr hne) h
    · rintro rfl
      exact OMA.P_mo_436850.zep_empty _
  · exact ⟨OMA.P_mo_436850.finite_forward hn p hp htop Ω hΩ hb,
      OMA.P_mo_436850.finite_backward hn p hp htop Ω hΩ hb⟩
