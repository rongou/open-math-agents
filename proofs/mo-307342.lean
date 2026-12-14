import OMAStatements.S_mo_307342

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Topology ContDiff
open scoped RealInnerProductSpace

namespace OMA.S_mo_307342

private theorem time_window {X : Type*} [TopologicalSpace X] (F : LocalFlow X)
    {K : Set X} (hK : IsCompact K) : ∃ ε > 0, runs F K ε := by
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ F.dom := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have ht' : t = 0 := ht
    subst t
    exact F.zero_mem x
  obtain ⟨U, V, hU, _, h0, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK F.isOpen_dom hsub
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨ε, hε, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  apply hUV
  refine ⟨hεU ?_, hKV hx⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht

private theorem zero_extension {X : Type*} [TopologicalSpace X] [T2Space X]
    (F : LocalFlow X) {K : Set X} (hK : IsCompact K) {t : ℝ}
    (ht : ∀ x ∈ K, (-t, x) ∈ F.dom) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ slice F t ∧
      ∀ a : X → ℝ, Continuous a → Function.support a ⊆ K →
        Continuous (pull F t a) ∧ Function.support (pull F t a) ⊆ L := by
  classical
  let L := (fun x => F.map (-t, x)) '' K
  have hpair (s : ℝ) : Continuous (fun x : X => (s, x)) :=
    continuous_const.prodMk continuous_id
  have hL : IsCompact L :=
    hK.image_of_continuousOn (F.map_cont.comp (hpair (-t)).continuousOn ht)
  have hLs : L ⊆ slice F t := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [slice] using (F.inverse (-t) x (ht x hx)).1
  refine ⟨L, hL, hLs, ?_⟩
  intro a ha hKa
  have hSupp : Function.support (pull F t a) ⊆ L := by
    intro x hx
    by_cases hd : x ∈ slice F t
    · refine ⟨F.map (t, x), hKa ?_, (F.inverse t x hd).2⟩
      intro hz
      exact hx (by simp [pull, hd, hz])
    · exact False.elim (hx (by simp [pull, hd]))
  have hOpen : IsOpen (slice F t) := F.isOpen_dom.preimage (hpair t)
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_), hSupp⟩
  by_cases hd : x ∈ slice F t
  · have hd' : ∀ᶠ y in 𝓝 x, y ∈ slice F t := hOpen.mem_nhds hd
    have hcont : ContinuousAt (fun y => F.weight (t, y) * a (F.map (t, y))) x := by
      refine ((F.weight_cont.comp (hpair t).continuousOn (fun _ h => h)).mul
        (ha.continuousOn.comp (F.map_cont.comp (hpair t).continuousOn (fun _ h => h))
          (mapsTo_univ _ _))).continuousAt hd'
    apply hcont.congr
    filter_upwards [hd'] with y hy
    simp [pull, hy]
  · have hxL : x ∉ L := fun h => hd (hLs h)
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
    exact (notMem_support.mp (fun h => hy (hSupp h))).symm

private theorem compact_neighborhood {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (x : Cosphere Ω) :
    ∃ K : Set (Cosphere Ω), IsCompact K ∧ K ∈ 𝓝 x := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp
    ((hΩ.preimage (continuous_fst : Continuous (Prod.fst : Phase d → _))).mem_nhds x.property.1)
  let C : Set (Phase d) := Metric.closedBall x.val (r / 2) ∩ {z | ‖z.2‖ = 1}
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq continuous_snd.norm continuous_const)
  have hsub : C ⊆ cosphereSet Ω := by
    intro z hz
    exact ⟨hrΩ (Metric.closedBall_subset_ball (by linarith) hz.1), hz.2⟩
  refine ⟨Subtype.val ⁻¹' C, ?_, ?_⟩
  · exact IsInducing.isCompact_preimage' (f := Subtype.val) IsEmbedding.subtypeVal.isInducing hC
      (by simpa [Subtype.range_coe] using hsub)
  · apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (show 0 < r / 2 by positivity))
    intro y hy
    exact ⟨Metric.ball_subset_closedBall hy, y.property.2⟩

private theorem supported_bump {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (x : Cosphere Ω) {U : Set (Cosphere Ω)} (hU : U ∈ 𝓝 x) :
    ∃ a : Phase d → ℝ, ContDiff ℝ ∞ a ∧ (∀ z, 0 ≤ a z) ∧ 0 < a x.val ∧
      Function.support (fun y : Cosphere Ω => a y.val) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump x.val := ⟨r / 2, r, by positivity, by linarith⟩
  exact ⟨b, b.contDiff, b.nonneg', b.pos_of_mem_ball (Metric.mem_ball_self hr), fun y hy =>
    hsub (show y.val ∈ Metric.ball x.val r from b.support_eq ▸ (show y.val ∈ Function.support b from hy))⟩

private theorem lintegral_pos_at_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {x : X}
    (hx : x ∈ μ.support) {g : X → ℝ} (hg : Continuous g) (hpos : 0 < g x) :
    0 < ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
  apply (lintegral_pos_iff_support hg.measurable.ennreal_ofReal).mpr
  apply (Measure.mem_support_iff_forall x).mp hx
  have he : Function.support (fun y => ENNReal.ofReal (g y)) = {y | 0 < g y} := by
    ext y
    exact (pos_iff_ne_zero.symm : ENNReal.ofReal (g y) ≠ 0 ↔
      0 < ENNReal.ofReal (g y)).trans ENNReal.ofReal_pos
  rw [he]
  exact (isOpen_lt continuous_const hg).mem_nhds hpos

private theorem local_propagation {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (F : LocalFlow (Cosphere Ω)) (μ : Measure (Cosphere Ω))
    (hInv : testInvariance F μ) {x : Cosphere Ω} (hx : x ∈ μ.support) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (t, x) ∈ F.dom ∧ F.map (t, x) ∈ μ.support := by
  obtain ⟨K, hK, hxK⟩ := compact_neighborhood hΩ x
  obtain ⟨ε, hε, hRun⟩ := time_window F hK
  have ht0 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-ε) ε :=
    isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
  have hD : ∀ᶠ t in 𝓝 (0 : ℝ), (t, x) ∈ F.dom :=
    ht0.mono (fun t ht => hRun ⟨ht, mem_of_mem_nhds hxK⟩)
  have hPair : Continuous (fun t : ℝ => (t, x)) :=
    continuous_id.prodMk continuous_const
  have hMap : ContinuousAt F.map ((0 : ℝ), x) :=
    F.map_cont.continuousAt (F.isOpen_dom.mem_nhds (F.zero_mem x))
  have hfx : ContinuousAt (fun t => F.map (t, x)) 0 :=
    ContinuousAt.comp' (f := fun t : ℝ => (t, x)) hMap hPair.continuousAt
  have hKi : ∀ᶠ t in 𝓝 (0 : ℝ), F.map (t, x) ∈ interior K := by
    apply hfx.eventually_mem
    rw [F.map_zero]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hxK)
  filter_upwards [ht0, hD, hKi] with t ht hd hKt
  refine ⟨hd, ?_⟩
  by_contra hn
  obtain ⟨U, hU, hμU⟩ := Measure.notMem_support_iff_exists.mp hn
  obtain ⟨a, ha, hapos, hay, hsub⟩ := supported_bump (F.map (t, x))
    (inter_mem (isOpen_interior.mem_nhds hKt) hU)
  have haK : Function.support (fun y : Cosphere Ω => a y.val) ⊆ K :=
    fun _ hy => interior_subset (hsub hy).1
  have hBack : ∀ y ∈ K, (-t, y) ∈ F.dom := fun y hy =>
    hRun ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩
  obtain ⟨_, _, _, hExt⟩ := zero_extension F hK hBack
  have hcont : Continuous (fun y : Cosphere Ω => a y.val) :=
    ha.continuous.comp continuous_subtype_val
  have hleft : 0 < ∫⁻ y, ENNReal.ofReal (pull F t (fun z => a z.val) y) ∂μ :=
    lintegral_pos_at_support hx (hExt _ hcont haK).1
    (show 0 < pull F t (fun y => a y.val) x by
      classical
      rw [pull, if_pos (show x ∈ slice F t from hd)]
      exact mul_pos (F.weight_pos _ hd) hay)
  rw [hInv K hK ε hε hRun t ht a ha (fun x => hapos x.val) haK] at hleft
  have hpos := (lintegral_pos_iff_support hcont.measurable.ennreal_ofReal).mp hleft
  have hle : μ (Function.support (fun x : Cosphere Ω => ENNReal.ofReal (a x.val))) ≤ μ U :=
    measure_mono (fun y hy => (hsub (fun hz => hy (by simp [hz]))).2)
  exact (not_lt_of_ge (hμU ▸ hle)) hpos

private theorem phase_open {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) : IsOpen (phaseSet Ω) :=
  (hΩ.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)

private theorem cosphere_in_phase {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (x : Cosphere Ω) : x.val ∈ phaseSet Ω :=
  ⟨x.property.1, norm_ne_zero_iff.mp (x.property.2.trans_ne one_ne_zero)⟩

private theorem normalize_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z : Phase d} (hz : z ∈ phaseSet Ω) : normalize z ∈ cosphereSet Ω := by
  refine ⟨hz.1, ?_⟩
  have h := norm_pos_iff.mpr hz.2
  simp [normalize, norm_smul, h.ne']

private theorem normalize_unit {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (x : Cosphere Ω) : normalize x.val = x.val := by
  have h : ‖x.val.2‖ = 1 := x.property.2
  simp [normalize, h]

private theorem normalize_dilate {d : ℕ} (z : Phase d) {r : ℝ} (hr : 0 < r) :
    normalize (dilate r z) = normalize z := by
  simp [normalize, dilate, norm_smul, abs_of_pos hr, mul_inv_rev, smul_smul, hr.ne']

private theorem normalize_cont {d : ℕ} {z : Phase d} (hz : z.2 ≠ 0) :
    ContinuousAt normalize z :=
  continuous_fst.continuousAt.prodMk
    ((continuous_snd.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).smul
      continuous_snd.continuousAt)

private theorem weight_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (m : ℝ) {z : Phase d} (hz : z ∈ phaseSet Ω) : 0 < radialWeight m z :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hz.2) _

private theorem weight_diff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (m : ℝ) {z : Phase d} (hz : z ∈ phaseSet Ω) :
    DifferentiableAt ℝ (radialWeight m) z :=
  (differentiableAt_snd.norm ℝ hz.2).rpow_const (Or.inl (norm_ne_zero_iff.mpr hz.2))

private theorem product_rule {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p : Phase d → ℝ} (hΩ : IsOpen Ω) (m : ℝ)
    (hp : DifferentiableOn ℝ p (phaseSet Ω)) (z) (hz : z ∈ phaseSet Ω) :
    hamiltonian (reduced m p) z =
      radialWeight m z • hamiltonian p z + p z • hamiltonian (radialWeight m) z := by
  have hz' := (phase_open hΩ).mem_nhds hz
  have h : fderiv ℝ (reduced m p) z =
      radialWeight m z • fderiv ℝ p z + p z • fderiv ℝ (radialWeight m) z :=
    ((weight_diff m hz).hasFDerivAt.mul ((hp z hz).differentiableAt hz').hasFDerivAt).fderiv
  simp only [hamiltonian, h, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    map_add, map_smul, Prod.smul_mk, Prod.mk_add_mk, smul_neg, neg_add]

private theorem conserved {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p : Phase d → ℝ} (hΩ : IsOpen Ω) (hp : DifferentiableOn ℝ p (phaseSet Ω))
    {I γ} (hγ : trajectory Ω p I γ) {s t} (hs : s ∈ I) (ht : t ∈ I) :
    p (γ s) = p (γ t) := by
  have hder (u : ℝ) (hu : u ∈ I) : HasDerivAt (p ∘ γ) 0 u := by
    let E := EuclideanSpace ℝ (Fin d)
    let D := fderiv ℝ p (γ u)
    let a : E := (InnerProductSpace.toDual ℝ E).symm (D.comp (ContinuousLinearMap.inl ℝ E E))
    let b : E := (InnerProductSpace.toDual ℝ E).symm (D.comp (ContinuousLinearMap.inr ℝ E E))
    have h₁ : D (b, 0) = ⟪a, b⟫ := by
      change (D.comp (ContinuousLinearMap.inl ℝ E E)) b = ⟪a, b⟫
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
        (x := b) (y := D.comp (ContinuousLinearMap.inl ℝ E E))).symm
    have h₂ : D (0, a) = ⟪b, a⟫ := by
      change (D.comp (ContinuousLinearMap.inr ℝ E E)) a = ⟪b, a⟫
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
        (x := a) (y := D.comp (ContinuousLinearMap.inr ℝ E E))).symm
    have hzero : D (hamiltonian p (γ u)) = 0 := by
      change D (b, -a) = 0
      have he : (b, -a) = (b, 0) - (0, a) := by simp
      rw [he, map_sub, h₁, h₂, real_inner_comm a b, sub_self]
    have hd := ((hp _ (hγ.2.2.1 hu)).differentiableAt
      ((phase_open hΩ).mem_nhds (hγ.2.2.1 hu))).hasFDerivAt
    have hd' : HasDerivAt (p ∘ γ) (D (hamiltonian p (γ u))) u :=
      hd.comp_hasDerivAt u (hγ.2.2.2 u hu)
    rwa [hzero] at hd'
  exact hγ.1.is_const_of_deriv_eq_zero hγ.2.1.isPreconnected
    (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hder u hu).deriv) hs ht

private theorem propagate_q {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {q : Phase d → ℝ} {m : ℝ} {Q : HamiltonFlow Ω q} (hR : Q.radial)
    (F : CosphereFlow m Q) (μ : Measure (Cosphere Ω)) (hInv : testInvariance F.toLocalFlow μ) :
    propagates q μ.support := by
  intro I γ hγ t₀ ht₀ h₀
  let ρ (t : I) : Cosphere Ω := ⟨normalize (γ t.val), normalize_mem (hγ.1.2.2.1 t.property)⟩
  let S : Set I := ρ ⁻¹' μ.support
  have hγc : ContinuousOn γ I := fun t ht => (hγ.1.2.2.2 t ht).continuousAt.continuousWithinAt
  have hnc : ContinuousOn (normalize ∘ γ) I := fun t ht =>
    (normalize_cont (hγ.1.2.2.1 ht).2).comp_continuousWithinAt (hγc t ht)
  have hc : Continuous ρ :=
    (continuousOn_iff_continuous_domRestrict.mp hnc).subtype_mk _
  have hClosed : IsClosed S := μ.isClosed_support.preimage hc
  have hOpen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hLocal := local_propagation hΩ F.toLocalFlow μ hInv (show ρ t ∈ μ.support from ht)
    have hTime : Tendsto (fun u : ℝ => u - t.val) (𝓝[I] t.val) (𝓝 0) := by
      have hc' : ContinuousWithinAt (fun u : ℝ => u - t.val) I t.val :=
        (continuous_id.sub continuous_const).continuousWithinAt
      simpa only [ContinuousWithinAt, sub_self] using hc'
    have hEventually : ∀ᶠ u in 𝓝[I] t.val,
        normalize (γ u) ∈ Subtype.val '' μ.support := by
      filter_upwards [hTime.eventually hLocal, self_mem_nhdsWithin] with u hu hui
      obtain ⟨hD, hE⟩ := Q.represents hγ.1 t.val t.property u hui
      have hpos := inv_pos.mpr (norm_pos_iff.mpr (hγ.1.2.2.1 t.property).2)
      obtain ⟨_, hscale⟩ := hR (u - t.val) (γ t.val) hD _ hpos
      refine ⟨F.map (u - t.val, ρ t), hu.2, ?_⟩
      rw [F.map_eq _ _ hu.1]
      change normalize (Q.map (u - t.val, dilate ‖(γ t.val).2‖⁻¹ (γ t.val))) = _
      rw [hscale, normalize_dilate _ hpos, hE]
    change S ∈ 𝓝 t
    rw [nhds_subtype_eq_comap_nhdsWithin I t]
    apply mem_of_superset (preimage_mem_comap hEventually)
    rintro u ⟨x, hx, he⟩
    change ρ u ∈ μ.support
    exact (Subtype.ext he : x = ρ u) ▸ hx
  have hI := hγ.1.2.1.isPreconnected
  have hAll : (univ : Set I) ⊆ S := by
    let _ := isPreconnected_iff_preconnectedSpace.mp hI
    obtain ⟨x, hx, he⟩ := h₀
    have he' : x = ρ ⟨t₀, ht₀⟩ := Subtype.ext he
    refine isPreconnected_univ.subset_isClopen ⟨hClosed, hOpen⟩
      ⟨⟨t₀, ht₀⟩, mem_univ _, ?_⟩
    change ρ ⟨t₀, ht₀⟩ ∈ μ.support
    exact he' ▸ hx
  exact fun t ht => ⟨ρ ⟨t, ht⟩, hAll (mem_univ (⟨t, ht⟩ : I)), rfl⟩

private theorem extend_tests {X : Type*} [TopologicalSpace X] [T2Space X] (F : LocalFlow X) :
    zeroExtension F := by
  intro K hK
  obtain ⟨ε, hε, hRun⟩ := time_window F hK
  exact ⟨ε, hε, hRun, fun t ht =>
    zero_extension F hK (fun y hy => hRun ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩)⟩

private theorem open_clock_image {I : Set ℝ} {τ : ℝ → ℝ} (hI : IsOpen I)
    (hC : ContinuousOn τ I) (hM : StrictMonoOn τ I) :
    IsOpen (τ '' I) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hx)
  obtain ⟨a, hla, hax⟩ := exists_between hl
  obtain ⟨b, hxb, hbr⟩ := exists_between hr
  have ha := hsub (show a ∈ Ioo l r from ⟨hla, hax.trans hr⟩)
  have hb := hsub (show b ∈ Ioo l r from ⟨hl.trans hxb, hbr⟩)
  have hab : a ≤ b := (hax.trans hxb).le
  have hAB : Icc a b ⊆ I := fun _ hy =>
    hsub ⟨hla.trans_le hy.1, hy.2.trans_lt hbr⟩
  apply mem_of_superset (Ioo_mem_nhds (hM ha hx hax) (hM hx hb hxb))
  intro y hy
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab (hC.mono hAB) ⟨hy.1.le, hy.2.le⟩
  exact ⟨t, hAB ht, e⟩

private theorem reparametrize {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p q c : Phase d → ℝ} {I γ} (hγ : trajectory Ω p I γ)
    (hc : ContinuousOn c (phaseSet Ω)) (hpos : ∀ z ∈ phaseSet Ω, 0 < c z)
    (hfield : ∀ t ∈ I, hamiltonian p (γ t) = c (γ t) • hamiltonian q (γ t))
    (hzero : ∀ t ∈ I, q (γ t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    changesTime Ω q c I γ t₀ := by
  classical
  obtain ⟨hI, hConv, hγD, hDeriv⟩ := hγ
  let w : ℝ → ℝ := I.piecewise (c ∘ γ) (fun _ => 0)
  have hw_eq : EqOn w (c ∘ γ) I := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have hwc : ContinuousOn (c ∘ γ) I :=
    hc.comp (fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt) hγD
  have hwC : ContinuousOn w I := hwc.congr hw_eq
  have hwM : Measurable w :=
    hwc.measurable_piecewise continuous_const.continuousOn hI.measurableSet
  let τ : ℝ → ℝ := fun t => ∫ s in t₀..t, w s
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt τ (c (γ t)) t := by
    have hab : uIcc t₀ t ⊆ I := hConv.ordConnected.uIcc_subset ht₀ ht
    change HasDerivAt (fun u => ∫ s in t₀..u, w s) ((c ∘ γ) t) t
    rw [← hw_eq ht]
    exact intervalIntegral.integral_hasDerivAt_right
      (hwC.mono hab).intervalIntegrable
      hwM.aestronglyMeasurable.stronglyMeasurableAtFilter
      ((hwC t ht).continuousAt (hI.mem_nhds ht))
  have hτc : ContinuousOn τ I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hτm : StrictMonoOn τ I := strictMonoOn_of_deriv_pos hConv hτc (fun t ht => by
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact hpos _ (hγD ht'))
  let σ := invFunOn τ I
  have hLeft : LeftInvOn σ τ I := hτm.injOn.leftInvOn_invFunOn
  have hRight : RightInvOn σ τ (τ '' I) := fun _ ht => invFunOn_eq ht
  have hσI : MapsTo σ (τ '' I) I := fun _ ht => invFunOn_mem ht
  have hJ : IsOpen (τ '' I) := open_clock_image hI hτc hτm
  have hJconv : Convex ℝ (τ '' I) := convex_iff_ordConnected.mpr <|
    isPreconnected_iff_ordConnected.mp (hConv.isPreconnected.image _ hτc)
  have hσc (u : ℝ) (hu : u ∈ τ '' I) : ContinuousAt σ u := by
    change Tendsto σ (𝓝 u) (𝓝 (σ u))
    rw [Filter.tendsto_def]
    intro V hV
    obtain ⟨U, hUV, hU, hσU⟩ := mem_nhds_iff.mp hV
    have hOpen' := open_clock_image (hI.inter hU)
      (hτc.mono inter_subset_left) (hτm.mono inter_subset_left)
    apply mem_of_superset (hOpen'.mem_nhds
      (show u ∈ τ '' (I ∩ U) from ⟨σ u, ⟨hσI hu, hσU⟩, hRight hu⟩))
    rintro _ ⟨v, ⟨hvI, hvU⟩, rfl⟩
    exact hUV ((hLeft hvI).symm ▸ hvU)
  refine ⟨τ, γ ∘ σ, intervalIntegral.integral_same, hτm,
    fun t ht => ⟨hpos _ (hγD ht), hd t ht⟩, ⟨⟨hJ, hJconv, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun _ ht => hγD (hσI ht)
  · intro u hu
    have hx := hσI hu
    have hne := (hpos _ (hγD hx)).ne'
    have hσd := HasDerivAt.of_local_left_inverse (hσc _ hu) (hd _ hx) hne
      (Filter.mem_of_superset (hJ.mem_nhds hu) fun _ h => hRight h)
    have hd' := (hDeriv _ hx).scomp u hσd
    rw [hfield _ hx, smul_smul, inv_mul_cancel₀ hne, one_smul] at hd'
    exact hd'
  · exact fun _ hu => hzero _ (hσI hu)
  · intro t ht
    exact congrArg γ (hLeft ht)

private theorem characteristic_orbit {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p : Phase d → ℝ} (hΩ : IsOpen Ω) (hp : DifferentiableOn ℝ p (phaseSet Ω))
    (P : HamiltonFlow Ω p) {z : Phase d} (hz : z ∈ phaseSet Ω) (hpz : p z = 0) :
    bicharacteristic Ω p {u | (u, z) ∈ P.dom} (fun u => P.map (u, z)) := by
  obtain ⟨h0, hmap⟩ := P.initial z hz
  have hOrb := P.orbit z hz
  exact ⟨hOrb, fun _ hu => (conserved hΩ hp hOrb h0 hu).symm.trans
    ((congrArg p hmap).trans hpz)⟩

private theorem orbit_subset {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p q c : Phase d → ℝ} (P : HamiltonFlow Ω p) (Q : HamiltonFlow Ω q)
    {z : Phase d} (hz : z ∈ phaseSet Ω)
    (hClock : changesTime Ω q c {u | (u, z) ∈ P.dom} (fun u => P.map (u, z)) 0) :
    projectedOrbit P z ⊆ projectedOrbit Q z := by
  obtain ⟨τ, η, hτ0, _, _, hη, he⟩ := hClock
  obtain ⟨h0, hstart⟩ := P.initial z hz
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hd, hmap⟩ := Q.represents hη.1 (τ 0) (mem_image_of_mem τ h0)
    (τ t) (mem_image_of_mem τ ht)
  simp only [hτ0, sub_zero] at hd hmap
  have hη0 : η 0 = z := by
    simpa only [hτ0, hstart] using he 0 h0
  rw [hη0] at hd hmap
  exact ⟨τ t, hd, congrArg normalize (hmap.trans (he t ht))⟩

private theorem flow_preserves_support {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {q : Phase d → ℝ} {m : ℝ} (hΩ : IsOpen Ω) (hq : DifferentiableOn ℝ q (phaseSet Ω))
    {Q : HamiltonFlow Ω q} (F : CosphereFlow m Q) {S : Set (Cosphere Ω)}
    (hZero : ∀ x ∈ S, q x.val = 0) (hProp : propagates q S)
    (t : ℝ) (x : Cosphere Ω) (ht : (t, x) ∈ F.dom) : F.map (t, x) ∈ S ↔ x ∈ S := by
  have forward (s : ℝ) (y : Cosphere Ω) (hs : (s, y) ∈ F.dom) (hy : y ∈ S) :
      F.map (s, y) ∈ S := by
    have hyD := cosphere_in_phase y
    obtain ⟨h0, hy0⟩ := Q.initial y.val hyD
    have hb := characteristic_orbit hΩ hq Q hyD (hZero y hy)
    have hstart : normalize (Q.map (0, y.val)) ∈ Subtype.val '' S :=
      ⟨y, hy, by rw [hy0, normalize_unit]⟩
    obtain ⟨w, hw, hval⟩ := hProp _ _ hb 0 h0 hstart s ((F.dom_eq s y).mp hs)
    exact (Subtype.ext (hval.trans (F.map_eq s y hs).symm) : w = F.map (s, y)) ▸ hw
  obtain ⟨hback, he⟩ := F.inverse t x ht
  exact ⟨fun h => by simpa only [he] using forward (-t) (F.map (t, x)) hback h,
    forward t x ht⟩

private theorem cover {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {p : Phase d → ℝ} (hΩ : IsOpen Ω) (hp : DifferentiableOn ℝ p (phaseSet Ω))
    (P : HamiltonFlow Ω p) {S : Set (Cosphere Ω)}
    (hZero : ∀ x ∈ S, p x.val = 0) (hProp : propagates p S) :
    S = projectedUnion P S := by
  ext y
  constructor
  · intro hy
    have h0 := P.initial y.val (cosphere_in_phase y)
    exact ⟨y, hy, hZero y hy, 0, h0.1, by rw [h0.2, normalize_unit]⟩
  · rintro ⟨x, hx, hzx, t, ht, he⟩
    have hxD := cosphere_in_phase x
    obtain ⟨h0, hmap⟩ := P.initial x.val hxD
    have hb := characteristic_orbit hΩ hp P hxD hzx
    have hp0 : normalize (P.map (0, x.val)) ∈ Subtype.val '' S :=
      ⟨x, hx, by rw [hmap, normalize_unit]⟩
    obtain ⟨z, hz, hzEq⟩ := hProp _ _ hb 0 h0 hp0 t ht
    exact (Subtype.ext (hzEq.trans he) : z = y) ▸ hz

end OMA.S_mo_307342

open OMA.S_mo_307342 in
theorem OMA.solution : type_of% @OMA.S_mo_307342.main := by
  intro d Ω hΩ m p hp P Q hR F μ _ hZero hInv
  have hprod := product_rule hΩ m hp
  have hW : DifferentiableOn ℝ (radialWeight m) (phaseSet Ω) :=
    fun _ hz => (weight_diff m hz).differentiableWithinAt
  have hq : DifferentiableOn ℝ (reduced m p) (phaseSet Ω) := hW.mul hp
  have hqc (z) (hz : z ∈ phaseSet Ω) (hpz : p z = 0) :
      hamiltonian (reduced m p) z = radialWeight m z • hamiltonian p z := by
    simp [hprod z hz, hpz]
  have hQ : propagates (reduced m p) μ.support := propagate_q hΩ hR F μ hInv
  have p_to_q (I γ) (hγ : bicharacteristic Ω p I γ) (t₀) (ht₀ : t₀ ∈ I) :
      changesTime Ω (reduced m p) (fun z => (radialWeight m z)⁻¹) I γ t₀ := by
    refine reparametrize hγ.1 (hW.continuousOn.inv₀ fun z hz => (weight_pos m hz).ne')
      (fun z hz => inv_pos.mpr (weight_pos m hz)) ?_ ?_ ht₀
    · intro t ht
      have hz := hγ.1.2.2.1 ht
      change hamiltonian p (γ t) =
        (radialWeight m (γ t))⁻¹ • hamiltonian (reduced m p) (γ t)
      rw [hqc _ hz (hγ.2 t ht), smul_smul, inv_mul_cancel₀ (weight_pos m hz).ne', one_smul]
    · intro t ht
      simp [reduced, hγ.2 t ht]
  have q_to_p (I γ) (hγ : bicharacteristic Ω (reduced m p) I γ) (t₀) (ht₀ : t₀ ∈ I) :
      changesTime Ω p (radialWeight m) I γ t₀ := by
    have hz (t) (ht : t ∈ I) : p (γ t) = 0 :=
      (mul_eq_zero.mp (hγ.2 t ht)).resolve_left (weight_pos m (hγ.1.2.2.1 ht)).ne'
    exact reparametrize hγ.1 hW.continuousOn (fun _ => weight_pos m)
      (fun t ht => hqc _ (hγ.1.2.2.1 ht) (hz t ht)) hz ht₀
  have hP : propagates p μ.support := by
    intro I γ hγ t₀ ht₀ h₀ t ht
    obtain ⟨τ, η, _, _, _, hη, he⟩ := p_to_q I γ hγ t₀ ht₀
    have hstart : normalize (η (τ t₀)) ∈ Subtype.val '' μ.support := he t₀ ht₀ ▸ h₀
    have h := hQ _ _ hη _ (mem_image_of_mem τ ht₀) hstart _ (mem_image_of_mem τ ht)
    simpa only [he t ht] using h
  have hZeroQ (x : Cosphere Ω) (hx : x ∈ μ.support) : reduced m p x.val = 0 := by
    simp [reduced, hZero x hx]
  have hOrbits (z : Phase d) (hz : z ∈ phaseSet Ω) (hpz : p z = 0) :
      projectedOrbit P z = projectedOrbit Q z := by
    have hqz : reduced m p z = 0 := by simp [reduced, hpz]
    exact Subset.antisymm
      (orbit_subset P Q hz
        (p_to_q _ _ (characteristic_orbit hΩ hp P hz hpz) 0 (P.initial z hz).1))
      (orbit_subset Q P hz
        (q_to_p _ _ (characteristic_orbit hΩ hq Q hz hqz) 0 (Q.initial z hz).1))
  exact ⟨extend_tests _, hprod, p_to_q, q_to_p, hOrbits,
    flow_preserves_support hΩ hq F hZeroQ hQ, hQ, hP,
    cover hΩ hq Q hZeroQ hQ, cover hΩ hp P hZero hP⟩
