import OMAReductions.R_mo_449019_R1

-- Credit: @bigdegenenergy

open Set MeasureTheory Filter Module
open scoped NNReal Topology
open OMA.S_mo_449019 (minkowski IsProperLorentz)

private abbrev Plane := Fin 2 → ℝ
private abbrev Pair := ℝ × ℝ

private noncomputable def nullCoords : Pair ≃ₗ[ℝ] Plane where
  toFun p := ![p.1 + p.2, p.1 - p.2]
  invFun v := ((v 0 + v 1) / 2, (v 0 - v 1) / 2)
  left_inv p := by apply Prod.ext <;> simp <;> ring
  right_inv v := by funext i; fin_cases i <;> simp <;> ring
  map_add' p q := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a p := by funext i; fin_cases i <;> simp <;> ring

private noncomputable def nullEquiv : Pair ≃L[ℝ] Plane :=
  nullCoords.toContinuousLinearEquiv

private lemma null_form (p q : Pair) :
    minkowski (d := 1) (nullEquiv p) (nullEquiv q) = -2 * (p.1 * q.2 + p.2 * q.1) := by
  simp only [minkowski, Fin.sum_univ_one]
  change -((p.1 + p.2) * (q.1 + q.2)) + (p.1 - p.2) * (q.1 - q.2) = _
  ring

private noncomputable def inNull (L : Plane →L[ℝ] Plane) : Pair →L[ℝ] Pair :=
  nullEquiv.symm.toContinuousLinearMap.comp (L.comp nullEquiv.toContinuousLinearMap)

private lemma diagonal (L : Plane →L[ℝ] Plane) (hL : IsProperLorentz (d := 1) L) :
    ∃ a b : ℝ, a * b = 1 ∧ inNull L (1, 0) = (a, 0) ∧ inNull L (0, 1) = (0, b) := by
  let D := inNull L
  have hform (p q : Pair) : (D p).1 * (D q).2 + (D p).2 * (D q).1 =
      p.1 * q.2 + p.2 * q.1 := by
    have he (r : Pair) : nullEquiv (D r) = L (nullEquiv r) :=
      nullEquiv.apply_symm_apply _
    have h := hL.1 (nullEquiv p) (nullEquiv q)
    rw [← he p, ← he q, null_form, null_form] at h
    linarith
  have hdet : LinearMap.det D.toLinearMap = 1 := by
    rw [← hL.2]
    exact LinearMap.det_conj L.toLinearMap nullCoords.symm
  let a := (D (1, 0)).1
  let c := (D (1, 0)).2
  let b := (D (0, 1)).1
  let e := (D (0, 1)).2
  have hac : a * c = 0 := by
    have h := hform (1, 0) (1, 0)
    change a * c + c * a = (1 : ℝ) * 0 + 0 * 1 at h
    linarith only [h, mul_comm a c]
  have had : a * e + c * b = 1 := by
    simpa [a, b, c, e] using hform (1, 0) (0, 1)
  have hd : a * e - b * c = 1 := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two] at hdet
    simpa [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, a, b, c, e] using hdet
  have hae : a * e = 1 := by linarith only [had, hd, mul_comm b c]
  have ha : a ≠ 0 := by intro hh; simp [hh] at hae
  have he : e ≠ 0 := by intro hh; simp [hh] at hae
  have hc : c = 0 := (mul_eq_zero.mp hac).resolve_left ha
  have hbc : b * e = 0 := by
    have h := hform (0, 1) (0, 1)
    change b * e + e * b = (0 : ℝ) * 1 + 1 * 0 at h
    linarith only [h, mul_comm b e]
  have hb : b = 0 := (mul_eq_zero.mp hbc).resolve_right he
  exact ⟨a, e, hae, Prod.ext rfl hc, Prod.ext hb rfl⟩

-- Use absolute continuity on the closed interval joining any two interior points.
private lemma affine_interval {l r t₀ c : ℝ} {K : ℝ≥0} {u : ℝ → ℝ}
    (ht₀ : t₀ ∈ Ioo l r) (hu : LipschitzOnWith K u (Ioo l r))
    (hd : ∀ᵐ t ∂volume.restrict (Ioo l r), HasDerivAt u c t) :
    EqOn u (fun t => c * t + (u t₀ - c * t₀)) (Ioo l r) := by
  intro t ht
  have hs : uIcc t₀ t ⊆ Ioo l r :=
    (show OrdConnected (Ioo l r) from inferInstance).uIcc_subset ht₀ ht
  let m : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hm (s : ℝ) : HasDerivAt m c s := by
    simpa [m] using m.hasFDerivAt.hasDerivAt (x := s)
  have hAC : AbsolutelyContinuousOnInterval (u - (m : ℝ → ℝ)) t₀ t :=
    ((hu.mono hs).absolutelyContinuousOnInterval).sub
      (m.lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval)
  have hd' : ∀ᵐ s, s ∈ uIcc t₀ t → HasDerivAt (u - (m : ℝ → ℝ)) 0 s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hd] with s hds hmem
    simpa only [sub_self] using (hds (hs hmem)).sub (hm s)
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hd'
  have hh := (hC t right_mem_uIcc).trans (hC t₀ left_mem_uIcc).symm
  change u t - c * t = u t₀ - c * t₀ at hh
  dsimp
  linarith

-- Vertical derivatives vanish, so a scalar component depends only on the first variable.
private lemma separate {l r u v s₀ t₀ : ℝ} {K : ℝ≥0} {w : Pair → ℝ}
    (hs₀ : s₀ ∈ Ioo l r) (ht₀ : t₀ ∈ Ioo u v)
    (hw : LipschitzOnWith K w (Ioo l r ×ˢ Ioo u v))
    (hd : ∀ᵐ s ∂volume.restrict (Ioo l r),
      ∀ᵐ t ∂volume.restrict (Ioo u v), HasDerivAt (fun z => w (s, z)) 0 t) :
    ∀ s ∈ Ioo l r, ∀ t ∈ Ioo u v, w (s, t) = w (s, t₀) := by
  intro s hs t ht
  have he : (fun z => w (z, t)) =ᵐ[volume.restrict (Ioo l r)] (fun z => w (z, t₀)) := by
    filter_upwards [hd, ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz hzmem
    have hLip := hw.comp (LipschitzWith.prodMk_left z).lipschitzOnWith
      (show MapsTo (Prod.mk z) (Ioo u v) (Ioo l r ×ˢ Ioo u v) from fun y hy => ⟨hzmem, hy⟩)
    simpa using affine_interval ht₀ hLip hz ht
  have hc (y : ℝ) (hy : y ∈ Ioo u v) : ContinuousOn (fun z => w (z, y)) (Ioo l r) :=
    hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hz, hy⟩)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioo (hc t ht) (hc t₀ ht₀) hs

private lemma ae_exists_interval {l r : ℝ} {p : ℝ → Prop} (h : l < r)
    (hp : ∀ᵐ s ∂volume.restrict (Ioo l r), p s) : ∃ s ∈ Ioo l r, p s := by
  have : (ae (volume.restrict (Ioo l r))).NeBot := ae_neBot.mpr (by
    intro hh
    have he := congrArg (fun μ : Measure ℝ => μ univ) hh
    simp [Measure.restrict_apply, Real.volume_Ioo, not_le_of_gt h] at he)
  obtain ⟨s, h₁, h₂⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and hp).exists
  exact ⟨s, h₁, h₂⟩

private def sliceCondition (g : Pair → Pair) (z : Pair) : Prop :=
  ∃ a b : ℝ, a * b = 1 ∧
    HasDerivAt (fun s => (g (s, z.2)).1) a z.1 ∧
    HasDerivAt (fun t => (g (z.1, t)).1) 0 z.2 ∧
    HasDerivAt (fun s => (g (s, z.2)).2) 0 z.1 ∧
    HasDerivAt (fun t => (g (z.1, t)).2) b z.2

private lemma box_affine {l r u v s₀ t₀ : ℝ} {K : ℝ≥0} {g : Pair → Pair}
    (hs₀ : s₀ ∈ Ioo l r) (ht₀ : t₀ ∈ Ioo u v)
    (hg : LipschitzOnWith K g (Ioo l r ×ˢ Ioo u v))
    (hd : ∀ᵐ z ∂volume.restrict (Ioo l r ×ˢ Ioo u v), sliceCondition g z) :
    ∃ a b c d : ℝ, EqOn g (fun z => (a * z.1 + c, b * z.2 + d)) (Ioo l r ×ˢ Ioo u v) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hd
  have hst := Measure.ae_ae_of_ae_prod hd
  have hswap : ∀ᵐ z ∂(volume.restrict (Ioo u v)).prod (volume.restrict (Ioo l r)),
      sliceCondition g z.swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd
  have hts := Measure.ae_ae_of_ae_prod hswap
  have hfst := LipschitzWith.prod_fst.comp_lipschitzOnWith hg
  have hsnd := LipschitzWith.prod_snd.comp_lipschitzOnWith hg
  have he₁ := separate hs₀ ht₀ hfst (by
    filter_upwards [hst] with s h
    filter_upwards [h] with t ht
    obtain ⟨a,b,h,ha,hz,hw,hb⟩ := ht
    exact hz)
  have hsw : LipschitzWith 1 (Prod.swap : Pair → Pair) := by
    apply Isometry.lipschitz
    rintro ⟨x, y⟩ ⟨s, t⟩
    simp [Prod.edist_eq, Prod.swap, max_comm]
  have he₂ := separate ht₀ hs₀
    (hsnd.comp hsw.lipschitzOnWith
      (show MapsTo Prod.swap (Ioo u v ×ˢ Ioo l r) (Ioo l r ×ˢ Ioo u v) from
        fun z hz => ⟨hz.2, hz.1⟩)) (by
    filter_upwards [hts] with t h
    filter_upwards [h] with s hs
    obtain ⟨a,b,h,ha,hz,hw,hb⟩ := hs
    exact hw)
  let F : ℝ → ℝ := fun s => (g (s, t₀)).1
  let G : ℝ → ℝ := fun t => (g (s₀, t)).2
  have hF := hfst.comp (LipschitzWith.prodMk_right t₀).lipschitzOnWith
    (show MapsTo (fun s => (s, t₀)) (Ioo l r) (Ioo l r ×ˢ Ioo u v) from
      fun s hs => ⟨hs, ht₀⟩)
  have hG := hsnd.comp (LipschitzWith.prodMk_left s₀).lipschitzOnWith
    (show MapsTo (Prod.mk s₀) (Ioo u v) (Ioo l r ×ˢ Ioo u v) from
      fun t ht => ⟨hs₀, ht⟩)
  have hprod : ∀ᵐ s ∂volume.restrict (Ioo l r), ∀ᵐ t ∂volume.restrict (Ioo u v),
      ∃ a b : ℝ, a * b = 1 ∧ HasDerivAt F a s ∧ HasDerivAt G b t := by
    filter_upwards [hst, ae_restrict_mem (μ := volume) measurableSet_Ioo] with s h hs
    filter_upwards [h, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t h ht
    obtain ⟨a,b,hab,ha,_,_,hb⟩ := h
    refine ⟨a, b, hab, ha.congr_of_eventuallyEq ?_, hb.congr_of_eventuallyEq ?_⟩
    · filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
      exact (he₁ z hz t ht).symm
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      exact (he₂ z hz s hs).symm
  obtain ⟨s₁, hs₁, hrow⟩ := ae_exists_interval (hs₀.1.trans hs₀.2) hprod
  let b := (deriv F s₁)⁻¹
  have hDb : ∀ᵐ t ∂volume.restrict (Ioo u v), HasDerivAt G b t := by
    filter_upwards [hrow] with t ht
    obtain ⟨a, b', hab, ha, hb⟩ := ht
    have hb' : b' = b := by
      change b' = (deriv F s₁)⁻¹
      rw [ha.deriv, inv_eq_of_mul_eq_one_right hab]
    simpa only [hb'] using hb
  have hDa : ∀ᵐ s ∂volume.restrict (Ioo l r), HasDerivAt F b⁻¹ s := by
    filter_upwards [hprod] with s hs
    obtain ⟨t, ht, hgood, hb⟩ := ae_exists_interval (ht₀.1.trans ht₀.2) (hs.and hDb)
    obtain ⟨a, b', hab, ha, hb'⟩ := hgood
    have he := hb'.deriv.symm.trans hb.deriv
    rw [he] at hab
    simpa only [inv_eq_of_mul_eq_one_left hab] using ha
  have hFa := affine_interval hs₀ hF hDa
  have hGa := affine_interval ht₀ hG hDb
  refine ⟨b⁻¹, b, F s₀ - b⁻¹ * s₀, G t₀ - b * t₀, ?_⟩
  intro z hz
  exact Prod.ext ((he₁ z.1 hz.1 z.2 hz.2).trans (hFa hz.1))
    ((he₂ z.2 hz.2 z.1 hz.1).trans (hGa hz.2))

private lemma slices_of_diagonal {g : Pair → Pair} {D : Pair →L[ℝ] Pair} {z : Pair}
    (h : HasFDerivAt g D z) {a b : ℝ} (hab : a * b = 1)
    (h₁ : D (1, 0) = (a, 0)) (h₂ : D (0, 1) = (0, b)) : sliceCondition g z := by
  have hx := (h.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).hasDerivAt
  have hy := (h.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).hasDerivAt
  change HasDerivAt (fun s => g (s, z.2)) (D (1, 0)) z.1 at hx
  change HasDerivAt (fun t => g (z.1, t)) (D (0, 1)) z.2 at hy
  rw [h₁] at hx
  rw [h₂] at hy
  exact ⟨a, b, hab, hx.fst, hy.fst, hx.snd, hy.snd⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_449019_R1.H1 := by
  classical
  intro Ω f hΩ hLip hLor x hx
  obtain ⟨K, V, hV, hf⟩ := hLip hx
  have hN : V ∩ Ω ∈ 𝓝 x := by
    rw [hΩ.nhdsWithin_eq hx] at hV
    exact inter_mem hV (hΩ.mem_nhds hx)
  let p := nullEquiv.symm x
  have hp : nullEquiv p = x := nullEquiv.apply_symm_apply x
  have hn : nullEquiv ⁻¹' (V ∩ Ω) ∈ 𝓝 p :=
    nullEquiv.continuous.continuousAt.preimage_mem_nhds (hp ▸ hN)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let I := Ioo (p.1 - ε) (p.1 + ε)
  let J := Ioo (p.2 - ε) (p.2 + ε)
  have hi : p.1 ∈ I := by dsimp [I]; constructor <;> linarith
  have hj : p.2 ∈ J := by dsimp [J]; constructor <;> linarith
  have hbox : I ×ˢ J ⊆ nullEquiv ⁻¹' (V ∩ Ω) := by
    simpa only [I, J, ← Real.ball_eq_Ioo, ball_prod_same] using hsub
  let g : Pair → Pair := fun z => nullEquiv.symm (f (nullEquiv z))
  have hg := nullEquiv.symm.lipschitz.comp_lipschitzOnWith
    (hf.comp nullEquiv.lipschitz.lipschitzOnWith
      (show MapsTo nullEquiv (I ×ˢ J) V from fun z hz => (hbox hz).1))
  haveI := nullEquiv.isAddHaarMeasure_map (volume : Measure Pair)
  have hq : Measure.QuasiMeasurePreserving nullEquiv volume volume :=
    ⟨nullEquiv.continuous.measurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  have hAE : ∀ᵐ z, z ∈ I ×ˢ J → sliceCondition g z := by
    filter_upwards [hq.ae hLor] with z hLor' hz
    have hL := hLor' (hbox hz).2
    have hdiff : DifferentiableAt ℝ f (nullEquiv z) := by
      by_contra hh
      have hdet := hL.2
      rw [fderiv_zero_of_not_differentiableAt hh] at hdet
      simpa using hdet
    have hd : HasFDerivAt g (inNull (fderiv ℝ f (nullEquiv z))) z :=
      nullEquiv.symm.hasFDerivAt.comp z (hdiff.hasFDerivAt.comp z nullEquiv.hasFDerivAt)
    obtain ⟨a,b,hab,h₁,h₂⟩ := diagonal _ hL
    exact slices_of_diagonal hd hab h₁ h₂
  obtain ⟨a,b,c,d,he⟩ := box_affine hi hj hg
    ((ae_restrict_iff' (isOpen_Ioo.prod isOpen_Ioo).measurableSet).mpr hAE)
  let D : Pair →L[ℝ] Pair :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let A := nullEquiv.toContinuousLinearMap.comp (D.comp nullEquiv.symm.toContinuousLinearMap)
  refine ⟨nullEquiv.symm ⁻¹' (I ×ˢ J), (isOpen_Ioo.prod isOpen_Ioo).preimage
    nullEquiv.symm.continuous, ⟨hi, hj⟩, ?_, A, nullEquiv (c,d), ?_⟩
  · intro y hy
    simpa using (hbox hy).2
  · intro y hy
    have hh := congrArg nullEquiv (he hy)
    change nullEquiv (nullEquiv.symm (f (nullEquiv (nullEquiv.symm y)))) =
      nullEquiv (D (nullEquiv.symm y) + (c,d)) at hh
    simpa [A, map_add] using hh
