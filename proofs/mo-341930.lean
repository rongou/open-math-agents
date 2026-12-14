import OMAStatements.S_mo_341930

open OMA.S_mo_341930

namespace OMA.P_mo_341930

open scoped Manifold ContDiff Topology

section Pointwise

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def coeffAt (α : OneForm (E := E) (M := M)) (p : M) (z : E) : E →L[ℝ] ℝ :=
  let chart := chartAt E p
  (α (chart.symm z)).comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => chart.symm w) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

private lemma coeffAt_apply_differentiableAt
    (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2))
    (p : M) (v : E) :
    DifferentiableAt ℝ (fun z : E => coeffAt α p z v) (chartAt E p p) := by
  let chart := chartAt E p
  let z₀ : E := chart p
  have hz₀ : z₀ ∈ chart.target := mem_chart_target E p
  let σ : E → TangentBundle 𝓘(ℝ, E) E :=
    fun z => Bundle.TotalSpace.mk' E z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  have hσ : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞ σ z₀ := by
    rw [Bundle.contMDiffAt_section]
    have hconst : (fun z : E => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z₀
        ⟨z, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v⟩).2) = fun _ => v := by
      funext z
      rw [trivializationAt_model_space_apply]
      rfl
    rw [hconst]
    exact contMDiffAt_const
  have hchart_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ chart.symm chart.target :=
    contMDiffOn_chart_symm
  have htm_within : ContMDiffOn (𝓘(ℝ, E).tangent) (𝓘(ℝ, E).tangent) ∞
      (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm chart.target)
      (Bundle.TotalSpace.proj ⁻¹' chart.target) :=
    hchart_symm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) chart.open_target.uniqueMDiffOn
  have hopen_pre : IsOpen ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) E → E) ⁻¹' chart.target) :=
    chart.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))
  have htm_at : ContMDiffAt (𝓘(ℝ, E).tangent) (𝓘(ℝ, E).tangent) ∞
      (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm chart.target) (σ z₀) :=
    htm_within.contMDiffAt (hopen_pre.mem_nhds hz₀)
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun z => (fun q : TangentBundle 𝓘(ℝ, E) M => α q.1 q.2)
        (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm chart.target (σ z))) z₀ :=
    (hα.contMDiffAt).comp z₀ (htm_at.comp z₀ hσ)
  have heq : (fun z : E => coeffAt α p z v) =ᶠ[𝓝 z₀]
      (fun z => (fun q : TangentBundle 𝓘(ℝ, E) M => α q.1 q.2)
        (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm chart.target (σ z))) := by
    filter_upwards [chart.open_target.mem_nhds hz₀] with z hz
    simp only [coeffAt, ContinuousLinearMap.comp_apply, σ, tangentMapWithin,
      Bundle.TotalSpace.mk', ContinuousLinearEquiv.coe_coe]
    rw [mfderivWithin_eq_mfderiv (chart.open_target.uniqueMDiffWithinAt hz)
      ((hchart_symm.contMDiffAt (chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp))]
    rfl
  have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z : E => coeffAt α p z v) z₀ :=
    hcomp.congr_of_eventuallyEq heq
  exact (mdifferentiableAt_iff_differentiableAt).mp (hmd.mdifferentiableAt (by simp))

private lemma coeffAt_differentiableAt
    (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2))
    (p : M) :
    DifferentiableAt ℝ (coeffAt α p) (chartAt E p p) := by
  let B := Module.finBasis ℝ E
  have hsum : coeffAt α p =
      fun z => ∑ i, (coeffAt α p z (B i)) • (B.coord i).toContinuousLinearMap := by
    funext z
    ext w
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
    conv_lhs => rw [← B.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum]
  exact DifferentiableAt.fun_sum fun i _ =>
    (coeffAt_apply_differentiableAt α hα p (B i)).smul_const _

private lemma eval_velocity_eq_coeffAt
    (α : OneForm (E := E) (M := M)) (p : M) (u : ℝ → M) (x₀ : ℝ)
    (hu_mem : u x₀ ∈ (chartAt E p).source)
    (hu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) u x₀) :
    α (u x₀) (velocity u x₀) = coeffAt α p (chartAt E p (u x₀)) (deriv (chartAt E p ∘ u) x₀) := by
  let chart := chartAt E p
  have hchart_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) chart (u x₀) :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt
      (chart.open_source.mem_nhds hu_mem)).mdifferentiableAt (by simp)
  have hchart_symm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm (chart (u x₀)) :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      (chart.open_target.mem_nhds (chart.map_source hu_mem))).mdifferentiableAt (by simp)
  have hcu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀ :=
    hchart_mdiff.comp x₀ hu_mdiff
  have hu_eq : u =ᶠ[𝓝 x₀] chart.symm ∘ (chart ∘ u) := by
    filter_upwards [hu_mdiff.continuousAt.preimage_mem_nhds (chart.open_source.mem_nhds hu_mem)]
      with x hx
    exact (chart.left_inv hx).symm
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) u x₀ =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm (chart (u x₀))).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀) := by
    rw [hu_eq.mfderiv_eq]
    exact mfderiv_comp x₀ hchart_symm_mdiff hcu_mdiff
  have hmf_cu : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀ (1 : ℝ) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart (u x₀))).symm (deriv (chart ∘ u) x₀) := by
    have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀ = fderiv ℝ (chart ∘ u) x₀ :=
      mfderiv_eq_fderiv
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀) (1 : ℝ) = deriv (chart ∘ u) x₀
    rw [h1]
    rfl
  have hvel : HEq (velocity (E := E) u x₀)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => chart.symm w) (chart (u x₀))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart (u x₀))).symm (deriv (chart ∘ u) x₀))) := by
    have hstep : velocity (E := E) u x₀ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm (chart (u x₀))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀ (1 : ℝ)) :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, E) (u x₀) => L (1 : ℝ)) hmf
    rw [hstep, hmf_cu]
    exact HEq.rfl
  have hsymm : u x₀ = chart.symm (chart (u x₀)) := (chart.left_inv hu_mem).symm
  have heval : ∀ {q₁ q₂ : M} (hq : q₁ = q₂)
      {w₁ : TangentSpace 𝓘(ℝ, E) q₁} {w₂ : TangentSpace 𝓘(ℝ, E) q₂},
      HEq w₁ w₂ → α q₁ w₁ = α q₂ w₂ := by
    rintro q₁ q₂ rfl w₁ w₂ hw
    cases hw
    rfl
  exact heval hsymm hvel

private lemma chart_mfderiv_velocity
    (p : M) (u : ℝ → M) (x₀ : ℝ)
    (hu_eq : u x₀ = p)
    (hu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) u x₀) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (chartAt E p p)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chartAt E p q) p
        (hu_eq ▸ velocity u x₀)) =
      deriv (chartAt E p ∘ u) x₀ := by
  subst hu_eq
  let chart := chartAt E (u x₀)
  have hchart_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) chart (u x₀) :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt
      (chart.open_source.mem_nhds (mem_chart_source E (u x₀)))).mdifferentiableAt (by simp)
  have hcomp_clm := mfderiv_comp x₀ hchart_mdiff hu_mdiff
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart (u x₀) (velocity u x₀) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀ (1 : ℝ) :=
    (congrArg (fun L => L (1 : ℝ)) hcomp_clm).symm
  rw [hcomp]
  have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀ = fderiv ℝ (chart ∘ u) x₀ :=
    mfderiv_eq_fderiv
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (chart ∘ u) x₀) (1 : ℝ) = deriv (chart ∘ u) x₀
  rw [h1]
  rfl

private lemma pointwise_eq
    (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2))
    (Γ : ℝ × ℝ → M) (δ : ℝ) (hδ : 0 < δ)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ
      (Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)))
    (t : ℝ) :
    let γ : ℝ → M := fun r => Γ (0, r)
    let X : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r) :=
      fun r => velocity (fun s => Γ (s, r)) 0
    deriv (fun s => α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t)) 0 =
      exteriorDerivative α (γ t) (X t) (velocity γ t) +
        deriv (fun r => α (γ r) (X r)) t := by
  dsimp only
  let p : M := Γ (0, t)
  let chart := chartAt E p
  let z₀ : E := chart p
  let c : ℝ × ℝ → E := fun q => chart (Γ q)
  have hU_open : IsOpen (Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) :=
    Metric.isOpen_ball.prod isOpen_univ
  have h0t_mem : ((0 : ℝ), t) ∈ Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ) :=
    ⟨Metric.mem_ball_self hδ, Set.mem_univ t⟩
  have hΓ_at : ∀ q ∈ Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ q :=
    fun q hq => hΓ.contMDiffAt (hU_open.mem_nhds hq)
  have hΓ_0t : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ (0, t) := hΓ_at (0, t) h0t_mem
  have hchart_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ chart p :=
    contMDiffOn_chart.contMDiffAt (chart.open_source.mem_nhds (mem_chart_source E p))
  have hc_mdiff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ c (0, t) :=
    hchart_at.comp (0, t) hΓ_0t
  have hc : ContDiffAt ℝ ∞ c (0, t) := (contMDiffAt_iff_contDiffAt).mp hc_mdiff
  have hc2 : ContDiffAt ℝ (2 : WithTop ℕ∞) c (0, t) :=
    hc.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), t), DifferentiableAt ℝ c q := by
    have h1 := hc2.eventually (by simp)
    filter_upwards [h1] with q hq
    exact hq.differentiableAt (by simp)
  have hΓ_src_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), t), Γ q ∈ chart.source :=
    hΓ_0t.continuousAt.preimage_mem_nhds (chart.open_source.mem_nhds (mem_chart_source E p))
  let c_s : ℝ × ℝ → E := fun q => fderiv ℝ c q (1, 0)
  let c_t : ℝ × ℝ → E := fun q => fderiv ℝ c q (0, 1)
  have hderiv_s : ∀ q, DifferentiableAt ℝ c q →
      HasDerivAt (fun s => c (s, q.2)) (c_s q) q.1 := by
    intro q hq
    have hpair : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact hq.hasFDerivAt.comp_hasDerivAt q.1 hpair
  have hderiv_t : ∀ q, DifferentiableAt ℝ c q →
      HasDerivAt (fun r => c (q.1, r)) (c_t q) q.2 := by
    intro q hq
    have hpair : HasDerivAt (fun r : ℝ => (q.1, r)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact hq.hasFDerivAt.comp_hasDerivAt q.2 hpair
  -- Neighborhood along s for fixed t
  have hs_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t) = coeffAt α p (c (s, t)) (c_t (s, t)) := by
    have hcont_s : ContinuousAt (fun s : ℝ => (s, t)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have h1 := hcont_s.preimage_mem_nhds hΓ_src_ev
    have h2 := hcont_s.preimage_mem_nhds hc_ev
    have h3 : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
    filter_upwards [h1, h2, h3] with s hs_src hs_diff hs_ball
    have hu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => Γ (s, r)) t := by
      have hpair : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (s, r)) t :=
        mdifferentiableAt_iff_differentiableAt.mpr
          ((differentiableAt_const s).prodMk differentiableAt_id)
      exact ((hΓ_at (s, t) ⟨hs_ball, Set.mem_univ t⟩).mdifferentiableAt (by simp)).comp t hpair
    rw [eval_velocity_eq_coeffAt α p (fun r => Γ (s, r)) t hs_src hu_mdiff]
    congr 1
    exact (hderiv_t (s, t) hs_diff).deriv
  -- Neighborhood along r for s = 0
  have hr_ev : ∀ᶠ r in 𝓝 t,
      α (Γ (0, r)) (velocity (fun s => Γ (s, r)) 0) = coeffAt α p (c (0, r)) (c_s (0, r)) := by
    have hcont_r : ContinuousAt (fun r : ℝ => ((0 : ℝ), r)) t :=
      continuousAt_const.prodMk continuousAt_id
    have h1 := hcont_r.preimage_mem_nhds hΓ_src_ev
    have h2 := hcont_r.preimage_mem_nhds hc_ev
    filter_upwards [h1, h2] with r hr_src hr_diff
    have hu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun s => Γ (s, r)) 0 := by
      have hpair : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, r)) 0 :=
        mdifferentiableAt_iff_differentiableAt.mpr
          (differentiableAt_id.prodMk (differentiableAt_const r))
      exact ((hΓ_at (0, r) ⟨Metric.mem_ball_self hδ, Set.mem_univ r⟩).mdifferentiableAt
        (by simp)).comp 0 hpair
    rw [eval_velocity_eq_coeffAt α p (fun s => Γ (s, r)) 0 hr_src hu_mdiff]
    congr 1
    exact (hderiv_s (0, r) hr_diff).deriv
  -- Derivatives of c_t along s and c_s along r
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ c) (0, t) :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hct_deriv : HasDerivAt (fun s => c_t (s, t))
      (fderiv ℝ (fderiv ℝ c) (0, t) (1, 0) (0, 1)) 0 := by
    have h1 : HasDerivAt (fun s => fderiv ℝ c (s, t)) (fderiv ℝ (fderiv ℝ c) (0, t) (1, 0)) 0 :=
      hfderiv_diff.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
    simpa only [map_zero, add_zero] using h1.clm_apply (hasDerivAt_const 0 ((0 : ℝ), (1 : ℝ)))
  have hcs_deriv : HasDerivAt (fun r => c_s (0, r))
      (fderiv ℝ (fderiv ℝ c) (0, t) (0, 1) (1, 0)) t := by
    have h1 : HasDerivAt (fun r => fderiv ℝ c (0, r)) (fderiv ℝ (fderiv ℝ c) (0, t) (0, 1)) t :=
      hfderiv_diff.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    simpa only [map_zero, add_zero] using h1.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  -- Derivatives of coeffAt ∘ c along s and r
  have hcoeff_diff : DifferentiableAt ℝ (coeffAt α p) z₀ :=
    coeffAt_differentiableAt α hα p
  have hc_0t_diff : DifferentiableAt ℝ c (0, t) := hc.differentiableAt (by simp)
  have hcoeff_s : HasDerivAt (fun s => coeffAt α p (c (s, t)))
      (fderiv ℝ (coeffAt α p) z₀ (c_s (0, t))) 0 := by
    have h1 : HasFDerivAt (coeffAt α p) (fderiv ℝ (coeffAt α p) z₀) (c (0, t)) :=
      hcoeff_diff.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) (hderiv_s (0, t) hc_0t_diff)
  have hcoeff_r : HasDerivAt (fun r => coeffAt α p (c (0, r)))
      (fderiv ℝ (coeffAt α p) z₀ (c_t (0, t))) t := by
    have h1 : HasFDerivAt (coeffAt α p) (fderiv ℝ (coeffAt α p) z₀) (c (0, t)) :=
      hcoeff_diff.hasFDerivAt
    exact h1.comp_hasDerivAt t (hderiv_t (0, t) hc_0t_diff)
  -- Product rule for both derivatives
  have hlhs_deriv : deriv (fun s => α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t)) 0 =
      fderiv ℝ (coeffAt α p) z₀ (c_s (0, t)) (c_t (0, t)) +
        coeffAt α p z₀ (fderiv ℝ (fderiv ℝ c) (0, t) (1, 0) (0, 1)) := by
    rw [Filter.EventuallyEq.deriv_eq hs_ev]
    have hprod := hcoeff_s.clm_apply hct_deriv
    simpa [c, z₀, p] using hprod.deriv
  have hrhs_deriv : deriv (fun r => α (Γ (0, r)) (velocity (fun s => Γ (s, r)) 0)) t =
      fderiv ℝ (coeffAt α p) z₀ (c_t (0, t)) (c_s (0, t)) +
        coeffAt α p z₀ (fderiv ℝ (fderiv ℝ c) (0, t) (0, 1) (1, 0)) := by
    rw [Filter.EventuallyEq.deriv_eq hr_ev]
    have hprod := hcoeff_r.clm_apply hcs_deriv
    simpa [c, z₀, p] using hprod.deriv
  -- Identify a and b in exteriorDerivative
  have ha_eq : NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
        (velocity (fun s => Γ (s, t)) 0)) = c_s (0, t) := by
    have hu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun s => Γ (s, t)) 0 := by
      have hpair : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, t)) 0 :=
        mdifferentiableAt_iff_differentiableAt.mpr
          (differentiableAt_id.prodMk (differentiableAt_const t))
      exact (hΓ_0t.mdifferentiableAt (by simp)).comp 0 hpair
    have h1 := chart_mfderiv_velocity p (fun s => Γ (s, t)) 0 rfl hu_mdiff
    rw [h1]
    exact (hderiv_s (0, t) hc_0t_diff).deriv
  have hb_eq : NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
        (velocity (fun r => Γ (0, r)) t)) = c_t (0, t) := by
    have hu_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => Γ (0, r)) t := by
      have hpair : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => ((0 : ℝ), r)) t :=
        mdifferentiableAt_iff_differentiableAt.mpr
          ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
      exact (hΓ_0t.mdifferentiableAt (by simp)).comp t hpair
    have h1 := chart_mfderiv_velocity p (fun r => Γ (0, r)) t rfl hu_mdiff
    rw [h1]
    exact (hderiv_t (0, t) hc_0t_diff).deriv
  have hext : exteriorDerivative α p (velocity (fun s => Γ (s, t)) 0)
      (velocity (fun r => Γ (0, r)) t) =
      fderiv ℝ (coeffAt α p) z₀ (c_s (0, t)) (c_t (0, t)) -
        fderiv ℝ (coeffAt α p) z₀ (c_t (0, t)) (c_s (0, t)) := by
    unfold exteriorDerivative
    change fderiv ℝ (coeffAt α p) z₀
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
            (velocity (fun s => Γ (s, t)) 0)))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
            (velocity (fun r => Γ (0, r)) t))) -
      fderiv ℝ (coeffAt α p) z₀
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
            (velocity (fun r => Γ (0, r)) t)))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z₀
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => chart q) p
            (velocity (fun s => Γ (s, t)) 0))) = _
    rw [ha_eq, hb_eq]
  -- Schwarz symmetry of second derivatives
  have hsymm : fderiv ℝ (fderiv ℝ c) (0, t) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ c) (0, t) (0, 1) (1, 0) :=
    hc2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  rw [hlhs_deriv, hext, hrhs_deriv, hsymm]
  ring

end Pointwise

end OMA.P_mo_341930

theorem OMA.solution : type_of% @OMA.S_mo_341930.main := by
  intro E M _ _ _ _ _ _ _ _ α hα _ _ _ Γ δ hδ hΓ _
  dsimp only
  congr 1
  funext t
  exact OMA.P_mo_341930.pointwise_eq α hα Γ δ hδ hΓ t
