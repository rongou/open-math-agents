import OMAStatements.S_mo_358002

/-
Crux. On the flat torus (ℝ/ℤ)² with product Haar probability measure μ, set
X = (sin(2πx)/(2π)) ∂x + cos(2πx)/2 and D = -(1/(2π)) X ∂y.
There exists a strongly continuous unitary group U on L²(μ) such that for every
f,v ∈ L²(μ), the derivative at zero of t ↦ U(t)f is i v if and only if (f,v)
belongs to the closure of the graph of D on all smooth complex functions.
For every t ∈ ℝ, m ∈ ℤ, and smooth complex function φ on ℝ/ℤ,
U(t)(φ(x) exp(2π i m y)) = J_(tm)(x)^(1/2) φ(Φ_(tm)(x)) exp(2π i m y),
where, in the coordinate z = exp(2π i x), Φ_s(z) is
((1+exp s)z+(1-exp s))/((1-exp s)z+(1+exp s))
and J_s(z) = 4 exp s / |(1-exp s)z+(1+exp s)|².
-/

open MeasureTheory Set WithLp
open scoped ComplexConjugate InnerProductSpace LinearPMap ENNReal Manifold ContDiff
open OMA.S_mo_358002

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem deriv_translate
    (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hadd : ∀ s t x, U (s+t) x = U s (U t x))
    {x y : H} (h : HasDerivAt (fun s => U s x) (Complex.I • y) 0) (t : ℝ) :
    HasDerivAt (fun s => U s x) (Complex.I • U t y) t := by
  let F := ((U t).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have g := F.hasFDerivAt.comp_hasDerivAt 0 h
  have g' : HasDerivAt (fun s => U (t+s) x) (Complex.I • U t y) (t-t) := by
    change HasDerivAt (fun s => U t (U s x)) (U t (Complex.I • y)) 0 at g
    simpa only [sub_self, hadd, map_smul] using g
  simpa only [add_comm t, sub_add_cancel] using g'.comp_sub_const t t

private theorem deriv_symmetric
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hzero : ∀ x, U 0 x = x)
    {x y v w : H}
    (hx : HasDerivAt (fun s => U s x) (Complex.I • y) 0)
    (hv : HasDerivAt (fun s => U s v) (Complex.I • w) 0) :
    inner ℂ y v = inner ℂ x w := by
  have h := hx.inner ℂ hv
  simp only [(U _).inner_map_map, hzero, inner_smul_right, inner_smul_left,
    Complex.conj_I] at h
  have he := h.unique (hasDerivAt_const (0 : ℝ) (inner ℂ x v))
  apply (mul_right_inj' Complex.I_ne_zero).mp
  linear_combination -he

variable [CompleteSpace H]

private theorem adjoint_core_hasDerivAt
    (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hz : ∀ x, U 0 x = x) (ha : ∀ s t x, U (s+t) x = U s (U t x))
    (hc : ∀ x, Continuous (fun t => U t x))
    (G : Submodule ℂ (H × H)) (hd : Dense (Prod.fst '' (G : Set (H × H))))
    (hder : ∀ x y, (x,y) ∈ G → HasDerivAt (fun s => U s x) (Complex.I • y) 0)
    (hinv : ∀ t x y, (x,y) ∈ G → (U t x, U t y) ∈ G)
    {v w : H} (hvw : (v,w) ∈ G.adjoint) :
    HasDerivAt (fun s => U s v) (Complex.I • w) 0 := by
  have hpair := (Submodule.mem_adjoint_iff G _).mp hvw
  have hflip (s : ℝ) (x y : H) : inner ℂ (U (-s) x) y = inner ℂ x (U s y) := by
    rw [← (U (-s)).inner_map_map x (U s y), ← ha, neg_add_cancel, hz]
  let f := fun s : ℝ => Complex.I • U s w
  have cf : Continuous f := (hc w).const_smul _
  have hid (t : ℝ) : U t v - v = ∫ s in 0..t, f s := by
    apply hd.eq_of_inner_right ℂ
    rintro x ⟨⟨a,b⟩, hab, rfl⟩
    have hs (s : ℝ) : HasDerivAt (fun r => inner ℂ a (U r v)) (inner ℂ a (f s)) s := by
      have hneg := (deriv_translate U ha (hder a b hab) (-s)).scomp s (hasDerivAt_neg s)
      have hneg' : HasDerivAt (fun r => U (-r) a) (-(Complex.I • U (-s) b)) s := by
        change HasDerivAt (fun r => U (-r) a) ((-1 : ℝ) • (Complex.I • U (-s) b)) s at hneg
        simpa only [neg_one_smul] using hneg
      have hh := hneg'.inner ℂ (hasDerivAt_const s v)
      have hi := sub_eq_zero.mp (hpair (U (-s) a) (U (-s) b) (hinv (-s) a b hab))
      simp only [inner_zero_right, zero_add, inner_neg_left, inner_smul_left, Complex.conj_I,
        neg_mul, neg_neg] at hh
      rw [hi, hflip, ← inner_smul_right] at hh
      simpa only [hflip, f] using hh
    have ci : Continuous (fun s => inner ℂ a (f s)) := (innerSL ℂ a).continuous.comp cf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc 0 t) => hs s) (ci.intervalIntegrable 0 t)
    have hlin := (innerSL ℂ a).intervalIntegral_comp_comm (cf.intervalIntegrable (μ := volume) 0 t)
    change (∫ s in 0..t, inner ℂ a (f s)) = inner ℂ a (∫ s in 0..t, f s) at hlin
    rw [inner_sub_right, ← hlin, hftc, hz]
  have hftc := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable (μ := volume) 0 0)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have heq (s : ℝ) : (∫ r in 0..s, f r) + v = U s v := (eq_sub_iff_add_eq.mp (hid s).symm)
  simpa only [heq, f, hz] using hftc.add_const v

private theorem graph_double_adjoint_subset_closure (G : Submodule ℂ (H × H)) :
    (G.adjoint.adjoint : Set (H × H)) ⊆ closure (G : Set (H × H)) := by
  let W := G.comap (WithLp.linearEquiv 2 ℂ (H × H)).toLinearMap
  intro p hp
  have hpp : WithLp.toLp 2 p ∈ Wᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : ((WithLp.ofLp w).2, -(WithLp.ofLp w).1) ∈ G.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro a b hab
      rw [Submodule.mem_orthogonal] at hw
      have h := hw (WithLp.toLp 2 (a,b)) (show WithLp.toLp 2 (a,b) ∈ W from hab)
      simpa [WithLp.prod_inner_apply, inner_neg_right, sub_neg_eq_add, add_comm] using h
    have h := (Submodule.mem_adjoint_iff G.adjoint p).mp hp _ _ hw'
    simp only [Prod.fst, Prod.snd, inner_neg_left] at h
    rw [WithLp.prod_inner_apply]
    change inner ℂ (WithLp.ofLp w).1 p.1 + inner ℂ (WithLp.ofLp w).2 p.2 = 0
    linear_combination -h
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hpp
  have hmaps : Set.MapsTo (WithLp.ofLp : WithLp 2 (H × H) → H × H) W G :=
    fun _ hw => hw
  exact hmaps.closure (WithLp.prod_continuous_ofLp 2 H H) hpp

private theorem generator_from_core
    (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hz : ∀ x, U 0 x = x) (ha : ∀ s t x, U (s+t) x = U s (U t x))
    (hc : ∀ x, Continuous (fun t => U t x))
    (G : Submodule ℂ (H × H)) (hd : Dense (Prod.fst '' (G : Set (H × H))))
    (hder : ∀ x y, (x,y) ∈ G → HasDerivAt (fun s => U s x) (Complex.I • y) 0)
    (hinv : ∀ t x y, (x,y) ∈ G → (U t x, U t y) ∈ G) :
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
      (A.graph : Set (H × H)) = closure (G : Set (H × H)) ∧
      ∀ x y, HasDerivAt (fun s => U s x) (Complex.I • y) 0 ↔ (x,y) ∈ A.graph := by
  let B := G.toLinearPMap
  have hB : B.graph = G := by
    apply Submodule.toLinearPMap_graph_eq
    intro p hp hp0
    rcases p with ⟨x,y⟩
    change x = 0 at hp0
    subst x
    have h := hder 0 y hp
    simp only [map_zero] at h
    have h' := h.unique (hasDerivAt_const (0 : ℝ) (0 : H))
    exact (smul_eq_zero.mp h').resolve_left Complex.I_ne_zero
  have hdB : Dense (B.domain : Set H) := by
    apply hd.mono
    rintro x ⟨⟨a,b⟩, hab, rfl⟩
    rw [← hB] at hab
    obtain ⟨v,hv,_⟩ := B.mem_graph_iff.mp hab
    exact hv ▸ v.property
  let A := B.adjoint
  have hA : A.graph = G.adjoint := (LinearPMap.adjoint_graph_eq_graph_adjoint hdB).trans
    (congrArg Submodule.adjoint hB)
  have hiff (x y : H) : HasDerivAt (fun s => U s x) (Complex.I • y) 0 ↔ (x,y) ∈ A.graph := by
    rw [hA]
    refine ⟨?_, adjoint_core_hasDerivAt U hz ha hc G hd hder hinv⟩
    intro h
    rw [Submodule.mem_adjoint_iff]
    exact fun a b hab => sub_eq_zero.mpr (deriv_symmetric U hz (hder a b hab) h)
  have hle : G ≤ A.graph := by
    rintro ⟨x,y⟩ hxy
    exact (hiff x y).mp (hder x y hxy)
  have hdA : Dense (A.domain : Set H) := by
    apply hd.mono
    rintro x ⟨⟨a,b⟩, hab, rfl⟩
    obtain ⟨v,hv,_⟩ := A.mem_graph_iff.mp (hle hab)
    exact hv ▸ v.property
  have he : A.graph.adjoint = A.graph := by
    apply le_antisymm
    · rintro ⟨u,v⟩ huv
      rw [Submodule.mem_adjoint_iff] at huv
      rw [hA, Submodule.mem_adjoint_iff]
      exact fun a b hab => huv a b (hle hab)
    · rintro ⟨u,v⟩ huv
      rw [Submodule.mem_adjoint_iff]
      exact fun a b hab => sub_eq_zero.mpr
        (deriv_symmetric U hz ((hiff a b).mpr hab) ((hiff u v).mpr huv))
  have hself : IsSelfAdjoint A := by
    apply LinearPMap.eq_of_eq_graph
    exact (LinearPMap.adjoint_graph_eq_graph_adjoint hdA).trans he
  refine ⟨A, hself, le_antisymm ?_ (hself.isClosed.closure_subset_iff.mpr hle), hiff⟩
  rw [← he, hA]
  exact graph_double_adjoint_subset_closure G

section IntegralKernel

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

private def kernelSections (k : C(M × M, ℂ)) : C(M, C(M, ℂ)) :=
  (k.comp ⟨Prod.swap, continuous_swap⟩).curry

private theorem kernelSections_apply (k : C(M × M, ℂ)) (x y : M) :
    kernelSections k y x = k (x,y) := rfl

private theorem kernelSections_norm (k : C(M × M, ℂ)) (y : M) :
    ‖kernelSections k y‖ ≤ ‖k‖ := by
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    fun x => ContinuousMap.norm_coe_le_norm k (x,y)

private theorem kernel_integrable (k : C(M × M, ℂ)) (f : Hilbert μ) :
    Integrable (fun y => f y • kernelSections k y) μ := by
  have hf : Integrable (f : M → ℂ) μ := (Lp.memLp f).integrable one_le_two
  exact hf.smul_bdd ‖k‖ (kernelSections k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (kernelSections_norm k))

private def kernelAction (k : C(M × M, ℂ)) : Hilbert μ →ₗ[ℂ] C(M, ℂ) where
  toFun f := ∫ y, f y • kernelSections k y ∂μ
  map_add' f g := by
    change (∫ y, (f+g) y • kernelSections k y ∂μ) = _
    rw [← integral_add (kernel_integrable μ k f) (kernel_integrable μ k g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, add_smul]
  map_smul' c f := by
    change (∫ y, (c • f) y • kernelSections k y ∂μ) = c • _
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_assoc]

private theorem kernelAction_bound (k : C(M × M, ℂ)) (f : Hilbert μ) :
    ‖kernelAction μ k f‖ ≤ ‖k‖ * (∫ y, ‖f y‖ ∂μ) := by
  change ‖∫ y, f y • kernelSections k y ∂μ‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono (kernel_integrable μ k f).norm
    (((Lp.memLp f).integrable one_le_two).norm.const_mul _)
  intro y
  change ‖f y • kernelSections k y‖ ≤ ‖k‖ * ‖f y‖
  rw [norm_smul, mul_comm ‖k‖]
  exact mul_le_mul_of_nonneg_left (kernelSections_norm k y) (norm_nonneg _)

private theorem integral_norm_L2_bound (f : Hilbert μ) :
    (∫ y, ‖f y‖ ∂μ) ≤ ‖f‖ * ((μ Set.univ) ^ (1 / 2 : ℝ)).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (Lp.memLp f).1
  have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    norm_num
  rw [he, eLpNorm_one_eq_lintegral_enorm] at h
  have ht : eLpNorm (f : M → ℂ) 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (by finiteness)
  rw [integral_norm_eq_lintegral_enorm (Lp.memLp f).1, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ht h

private def integralKernelOp (k : C(M × M, ℂ)) : Hilbert μ →L[ℂ] Hilbert μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp <|
    (kernelAction μ k).mkContinuous (‖k‖ * ((μ Set.univ) ^ (1 / 2 : ℝ)).toReal)
      fun f => by
        calc
          ‖kernelAction μ k f‖ ≤ ‖k‖ * (∫ y, ‖f y‖ ∂μ) := kernelAction_bound μ k f
          _ ≤ ‖k‖ * (‖f‖ * ((μ Set.univ) ^ (1 / 2 : ℝ)).toReal) :=
            mul_le_mul_of_nonneg_left (integral_norm_L2_bound μ f) (norm_nonneg _)
          _ = _ := by ring

private theorem kernelAction_apply (k : C(M × M, ℂ)) (f : Hilbert μ) (x : M) :
    kernelAction μ k f x = ∫ y, k (x,y) * f y ∂μ := by
  have h := (ContinuousMap.evalCLM ℂ x).integral_comp_comm (kernel_integrable μ k f)
  simpa only [kernelAction, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.evalCLM_apply,
    ContinuousMap.smul_apply, kernelSections_apply, smul_eq_mul, mul_comm (k (_, _))] using h.symm

private theorem integralKernelOp_hasKernel (k : C(M × M, ℂ)) :
    HasKernel μ (integralKernelOp μ k) k := by
  intro f
  change ∀ᵐ x ∂μ, (ContinuousMap.toLp 2 μ ℂ (kernelAction μ k f)) x = _
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (kernelAction μ k f)]
    with x hx
  exact hx.trans (kernelAction_apply μ k f x)

private theorem no_continuous_kernel_of_unbounded
    [μ.IsOpenPosMeasure] (V : Hilbert μ → Hilbert μ) (x : M)
    (a : ℕ → Hilbert μ) (b : ℕ → C(M, ℂ)) (C : ℝ)
    (ha : ∀ m, (∫ y, ‖a m y‖ ∂μ) ≤ C)
    (hb : ∀ m, V (a m) = ContinuousMap.toLp 2 μ ℂ (b m))
    (hu : ∀ c : ℝ, ∃ m, c < ‖b m x‖)
    (k : C(M × M, ℂ)) (hk : HasKernel μ V k) : False := by
  obtain ⟨m, hm⟩ := hu (‖k‖ * C)
  have h : b m = kernelAction μ k (a m) := by
    ext z
    have h₁ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (b m)
    rw [← hb] at h₁
    have h₂ : (b m : M → ℂ) =ᵐ[μ] kernelAction μ k (a m) := by
      filter_upwards [h₁, hk (a m)] with w hw hv
      exact hw.symm.trans (hv.trans (kernelAction_apply μ k (a m) w).symm)
    exact congrFun (((b m).continuous.ae_eq_iff_eq μ
      (kernelAction μ k (a m)).continuous).mp h₂) z
  have hbound := (ContinuousMap.norm_coe_le_norm (b m) x).trans
    ((h ▸ le_rfl : ‖b m‖ ≤ ‖kernelAction μ k (a m)‖).trans
      ((kernelAction_bound μ k (a m)).trans
        (mul_le_mul_of_nonneg_left (ha m) (norm_nonneg _))))
  exact (not_lt_of_ge hbound) hm

end IntegralKernel

universe u

section FlatTorus

private abbrev TorusCircle := AddCircle (1 : ℝ)
private abbrev Torus := ULift.{u} TorusCircle × TorusCircle

private instance : SecondCountableTopology (ULift.{u} TorusCircle) :=
  Homeomorph.ulift.isEmbedding.secondCountableTopology

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def circleChart (a : ℝ) : OpenPartialHomeomorph TorusCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

private def circleCut (x : TorusCircle) : ℝ := if x = 0 then 1/2 else 0

private theorem mem_circleChart_cut (x : TorusCircle) : x ∈ (circleChart (circleCut x)).source := by
  change x ≠ (circleCut x : TorusCircle)
  by_cases hx : x = 0
  · subst x
    have h := AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      (a := (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) ∈ Ico 0 1)
    rw [circleCut, if_pos rfl, ne_comm]
    exact fun he => (by norm_num : (1/2 : ℝ) ≠ 0) (h.mp he)
  · simpa [circleCut, hx] using hx

private def torusCoords : (ℝ × ℝ) ≃L[ℝ] Coordinates 2 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm

private def torusChart (p : Torus.{u}) : OpenPartialHomeomorph Torus.{u} (Coordinates 2) :=
  ((Homeomorph.ulift.transOpenPartialHomeomorph (circleChart (circleCut p.1.down))).prod
    (circleChart (circleCut p.2))).transHomeomorph
    torusCoords.toHomeomorph

private instance torusChartedSpace : ChartedSpace (Coordinates 2) Torus.{u} where
  atlas := range torusChart
  chartAt := torusChart
  chart_mem_atlas p := mem_range_self p
  mem_chart_source p := ⟨mem_circleChart_cut p.1.down, mem_circleChart_cut p.2⟩

private theorem circle_chart_translation (a : ℝ) {z : ℝ}
    (hz : (z : TorusCircle) ∈ (circleChart a).source) :
    (fun w : ℝ => circleChart a (w : TorusCircle)) =ᶠ[nhds z]
      (fun w => w + (circleChart a (z : TorusCircle) - z)) := by
  let d := circleChart a (z : TorusCircle) - z
  have hrep : ((circleChart a (z : TorusCircle) : ℝ) : TorusCircle) = (z : TorusCircle) :=
    (circleChart a).left_inv hz
  have hdz : (d : TorusCircle) = 0 := by
    change ((circleChart a (z : TorusCircle) - z : ℝ) : TorusCircle) = 0
    rw [AddCircle.coe_sub, hrep, sub_self]
  have hmem : z+d ∈ (circleChart a).target := by
    rw [show z + d = circleChart a (z : TorusCircle) by dsimp [d]; ring]
    exact (circleChart a).map_source hz
  have hn : ∀ᶠ w : ℝ in nhds z, w+d ∈ (circleChart a).target :=
    (continuous_id.add continuous_const).continuousAt.eventually
      ((circleChart a).open_target.eventually_mem hmem)
  filter_upwards [hn] with w hw
  have e := (circleChart a).right_inv hw
  change circleChart a ((w+d : ℝ) : TorusCircle) = w+d at e
  simpa only [AddCircle.coe_add, hdz, add_zero] using e

private theorem torus_chart_translation (p q : Torus.{u}) {z : Coordinates 2}
    (hz : z ∈ ((torusChart p).symm ≫ₕ torusChart q).source) :
    (fun w => ((torusChart p).symm ≫ₕ torusChart q) w) =ᶠ[nhds z]
      (fun w => w + (((torusChart p).symm ≫ₕ torusChart q) z - z)) := by
  let a := circleCut q.1.down
  let b := circleCut q.2
  let e := torusCoords.symm
  have hh : (torusChart p).symm z ∈ (torusChart q).source :=
    (show z ∈ (torusChart p).symm.source ∩ (torusChart p).symm ⁻¹' (torusChart q).source by
      rwa [OpenPartialHomeomorph.trans_source] at hz).2
  have h₁ : ((e z).1 : TorusCircle) ∈ (circleChart a).source := hh.1
  have h₂ : ((e z).2 : TorusCircle) ∈ (circleChart b).source := hh.2
  have h₁' := (circle_chart_translation a h₁).comp_tendsto
    (e.continuous.fst.continuousAt (x := z))
  have h₂' := (circle_chart_translation b h₂).comp_tendsto
    (e.continuous.snd.continuousAt (x := z))
  filter_upwards [h₁', h₂'] with w hw₁ hw₂
  change circleChart a ((e w).1 : TorusCircle) =
    (e w).1 + (circleChart a ((e z).1 : TorusCircle) - (e z).1) at hw₁
  change circleChart b ((e w).2 : TorusCircle) =
    (e w).2 + (circleChart b ((e z).2 : TorusCircle) - (e z).2) at hw₂
  let F := fun w : Coordinates 2 =>
    (circleChart a ((e w).1 : TorusCircle), circleChart b ((e w).2 : TorusCircle))
  have he : F w = e w + (F z - e z) := Prod.ext hw₁ hw₂
  change torusCoords (F w) = w + (torusCoords (F z) - z)
  rw [he, map_add, map_sub]
  simp [e]

private instance torusIsManifold : IsManifold (Model 2) ∞ Torus.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  have hz' : z ∈ ((torusChart p).symm ≫ₕ torusChart q).source := hz.1
  apply ContDiffAt.contDiffWithinAt
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    (torus_chart_translation p q hz')

private def torusQuotient (z : Coordinates 2) : Torus.{u} :=
  (ULift.up ((torusCoords.symm z).1 : TorusCircle), ((torusCoords.symm z).2 : TorusCircle))

private theorem torusQuotient_surjective : Function.Surjective torusQuotient := by
  rintro ⟨⟨x⟩,y⟩
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      exact ⟨torusCoords (a,b), by simp [torusQuotient]⟩

private theorem smooth_of_torus_lift {f : Torus.{u} → ℂ} (hf : ContDiff ℝ ∞ (f ∘ torusQuotient)) :
    ContMDiff (Model 2) 𝓘(ℝ, ℂ) ∞ f := by
  rw [contMDiff_iff]
  refine ⟨?_, ?_⟩
  · exact (Topology.IsQuotientMap.continuous_iff
      (((((Homeomorph.ulift.symm : TorusCircle ≃ₜ ULift TorusCircle).isOpenQuotientMap).comp
          (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))).prodMap
        (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))).isQuotientMap.comp
          torusCoords.symm.toHomeomorph.isQuotientMap)).mpr hf.continuous
  · intro x y
    exact hf.contDiffOn

end FlatTorus

section GeometricKernel

private def torusMeasure : Measure Torus.{u} :=
  ((@AddCircle.haarAddCircle 1 inferInstance).map ULift.up).prod
    (@AddCircle.haarAddCircle 1 inferInstance)

private instance : IsProbabilityMeasure torusMeasure.{u} := by
  unfold torusMeasure
  infer_instance

private instance : torusMeasure.{u}.IsOpenPosMeasure := by
  letI : ((@AddCircle.haarAddCircle 1 inferInstance).map
      (ULift.up : TorusCircle → ULift.{u} TorusCircle)).IsOpenPosMeasure :=
    continuous_uliftUp.isOpenPosMeasure_map ULift.up_surjective
  unfold torusMeasure
  infer_instance

private def mode (m : ℤ) : C(Torus.{u}, ℂ) :=
  (fourier m).comp ⟨Prod.snd, continuous_snd⟩

private theorem norm_mode (m : ℤ) (x : Torus.{u}) : ‖mode m x‖ = 1 := Circle.norm_coe _

private def r : ℂ := Real.exp (-1 : ℝ)

private theorem norm_r : ‖r‖ = Real.exp (-1 : ℝ) := by
  rw [r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem norm_r_lt : ‖r‖ < 1 := by
  rw [norm_r, Real.exp_lt_one_iff]
  norm_num

private def kernelBase (x y : Torus.{u}) : ℂ :=
  r * mode 1 x * mode (-1) y

private theorem norm_kernelBase (x y : Torus.{u}) : ‖kernelBase x y‖ = ‖r‖ := by
  simp only [kernelBase, norm_mul, norm_mode, mul_one]

private theorem kernel_denominator_ne (x y : Torus.{u}) : 1 - kernelBase x y ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_kernelBase] at he
  exact (ne_of_lt norm_r_lt) he.symm

private theorem contDiff_mode_lift (m : ℤ) :
    ContDiff ℝ ∞ (mode m ∘ torusQuotient) := by
  change ContDiff ℝ ∞ (fun z : Coordinates 2 =>
    fourier m ((torusCoords.symm z).2 : TorusCircle))
  simp_rw [fourier_coe_apply]
  have hc : ContDiff ℝ ∞ (fun z : Coordinates 2 => ((torusCoords.symm z).2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (torusCoords.symm.contDiff.snd)
  exact Complex.contDiff_exp.comp (((contDiff_const.mul hc).div_const (1 : ℂ)))

private def geometricKernel : SmoothKernel 2 Torus.{u} :=
  ⟨fun z => (1 - kernelBase z.1 z.2)⁻¹, by
    rw [contMDiff_iff]
    have hq : Continuous (fun z : Torus.{u} × Torus.{u} => kernelBase z.1 z.2) := by
      exact (continuous_const.mul ((mode 1).continuous.comp continuous_fst)).mul
        ((mode (-1)).continuous.comp continuous_snd)
    refine ⟨(continuous_const.sub hq).inv₀ (fun z => kernel_denominator_ne z.1 z.2), ?_⟩
    intro x y
    change ContDiffOn ℝ ∞
      (fun z : Coordinates 2 × Coordinates 2 =>
        (1 - kernelBase (torusQuotient z.1) (torusQuotient z.2))⁻¹) _
    have hd : ContDiff ℝ ∞ (fun z : Coordinates 2 × Coordinates 2 =>
        1 - kernelBase (torusQuotient z.1) (torusQuotient z.2)) :=
      contDiff_const.sub ((contDiff_const.mul ((contDiff_mode_lift 1).comp contDiff_fst)).mul
        ((contDiff_mode_lift (-1)).comp contDiff_snd))
    exact (hd.inv (fun z => kernel_denominator_ne _ _)).contDiffOn⟩

private def geometricKernelC : C(Torus.{u} × Torus.{u}, ℂ) :=
  ⟨geometricKernel.{u}, geometricKernel.{u}.contMDiff.continuous⟩

private def modeL2 (m : ℤ) : Hilbert torusMeasure.{u} :=
  ContinuousMap.toLp 2 torusMeasure.{u} ℂ (mode m)

private theorem modeL2_integral_norm (m : ℤ) :
    (∫ y : Torus.{u}, ‖modeL2.{u} m y‖ ∂torusMeasure.{u}) = 1 := by
  trans ∫ _ : Torus.{u}, (1 : ℝ) ∂torusMeasure.{u}
  · apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) torusMeasure.{u} (mode m)]
      with x hx
    exact congrArg norm hx |>.trans (norm_mode m x)
  · simp

private theorem kernelBase_pow (x y : Torus.{u}) (j : ℕ) :
    kernelBase x y ^ j = r ^ j * mode j x * mode (-(j : ℤ)) y := by
  induction j with
  | zero => simp [mode, ContinuousMap.comp_apply, fourier_zero]
  | succ j ih =>
    rw [pow_succ, pow_succ, ih]
    have h₁ : mode ((j+1 : ℕ) : ℤ) x = mode j x * mode 1 x := by
      rw [Int.natCast_succ]
      exact fourier_add
    have h₂ : mode (-((j+1 : ℕ) : ℤ)) y = mode (-(j : ℤ)) y * mode (-1) y := by
      rw [Int.natCast_succ, neg_add]
      exact fourier_add
    rw [h₁, h₂]
    unfold kernelBase
    ring

private theorem integral_mode_pair (j m : ℕ) :
    (∫ y, mode (-(j : ℤ)) y * mode m y ∂torusMeasure.{u}) = if j = m then 1 else 0 := by
  unfold torusMeasure
  change (∫ y : Torus.{u}, fourier (-(j : ℤ)) y.2 * fourier (m : ℤ) y.2
    ∂((AddCircle.haarAddCircle.map ULift.up).prod AddCircle.haarAddCircle)) = _
  rw [integral_prod]
  · simp only [integral_const, probReal_univ, one_smul]
    change fourierCoeff (T := (1 : ℝ)) (fourier (m : ℤ)) (j : ℤ) = _
    rw [fourierCoeff_fourier]
    simp [Pi.single_apply, eq_comm]
  · exact (((mode (-(j : ℤ))).continuous).mul (mode m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem geometricKernel_mode (m : ℕ) :
    integralKernelOp torusMeasure.{u} geometricKernelC.{u} (modeL2.{u} m) =
      (r ^ m) • modeL2.{u} m := by
  change ContinuousMap.toLp 2 torusMeasure.{u} ℂ (kernelAction torusMeasure.{u} geometricKernelC.{u} (modeL2.{u} m))
    = (r ^ m) • ContinuousMap.toLp 2 torusMeasure.{u} ℂ (mode m)
  rw [← map_smul]
  congr 1
  ext x
  rw [kernelAction_apply]
  trans ∫ y, (1 - kernelBase x y)⁻¹ * mode m y ∂torusMeasure.{u}
  · apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) torusMeasure.{u} (mode m)] with y hy
    change (1 - kernelBase x y)⁻¹ *
      ContinuousMap.toLp 2 torusMeasure.{u} ℂ (mode m) y = _
    rw [hy]
  let F (j : ℕ) (y : Torus.{u}) := kernelBase x y ^ j * mode m y
  have hc : ∀ j, Continuous (F j) := by
    intro j
    exact (((continuous_const (y := r * mode 1 x)).mul (mode (-1)).continuous).pow j).mul
      (mode m).continuous
  have hs : Summable (fun j => ∫ y, ‖F j y‖ ∂torusMeasure.{u}) := by
    have hn (j : ℕ) (y : Torus.{u}) : ‖F j y‖ = ‖r‖ ^ j := by
      simp only [F, norm_mul, norm_pow, norm_kernelBase, norm_mode, mul_one]
    simp only [hn, integral_const, probReal_univ, one_smul]
    exact summable_geometric_of_lt_one (norm_nonneg _) norm_r_lt
  calc
    _ = ∫ y, ∑' j, F j y ∂torusMeasure.{u} := by
      congr 1
      funext y
      rw [← tsum_geometric_of_norm_lt_one (show ‖kernelBase x y‖ < 1 by
        rw [norm_kernelBase]; exact norm_r_lt), ← tsum_mul_right]
    _ = ∑' j, ∫ y, F j y ∂torusMeasure.{u} :=
      (integral_tsum_of_summable_integral_norm (fun j => (hc j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hs).symm
    _ = _ := by
      have hi (j : ℕ) : (∫ y, F j y ∂torusMeasure.{u}) =
          if j = m then r ^ m * mode m x else 0 := by
        simp_rw [F, kernelBase_pow, mul_assoc (r ^ j * mode j x)]
        rw [integral_const_mul, integral_mode_pair.{u}]
        split_ifs with h
        · simp [h]
        · simp
      simp_rw [hi]
      rw [tsum_eq_single m (fun j hj => if_neg hj)]
      simp [ContinuousMap.smul_apply, smul_eq_mul]

end GeometricKernel

section TorusMetric

open Bundle

private theorem torus_coordChange_id (p q x : Torus.{u})
    (hp : x ∈ (torusChart p).source) (hq : x ∈ (torusChart q).source) :
    (tangentBundleCore (Model 2) Torus.{u}).coordChange
      (achart (Coordinates 2) p) (achart (Coordinates 2) q) x =
      (1 : Coordinates 2 →L[ℝ] Coordinates 2) := by
  rw [tangentBundleCore_coordChange_achart]
  change fderivWithin ℝ (fun z => ((torusChart p).symm ≫ₕ torusChart q) z)
    (Set.range (id : Coordinates 2 → Coordinates 2)) (torusChart p x) = _
  rw [Set.range_id, fderivWithin_univ]
  have hz : torusChart p x ∈ ((torusChart p).symm ≫ₕ torusChart q).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(torusChart p).map_source hp, by
      simpa [(torusChart p).left_inv hp] using hq⟩
  have hh := (hasFDerivAt_id (𝕜 := ℝ) (torusChart p x)).add_const
    (((torusChart p).symm ≫ₕ torusChart q) (torusChart p x) - torusChart p x)
  exact (hh.congr_of_eventuallyEq (torus_chart_translation p q hz)).fderiv

private theorem torus_symmL (p x : Torus.{u}) (hx : x ∈ (torusChart p).source) :
    (trivializationAt (Coordinates 2) (TangentSpace (Model 2)) p).symmL ℝ x =
      (1 : Coordinates 2 →L[ℝ] Coordinates 2) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx]
  exact torus_coordChange_id p x x hx (mem_chart_source (Coordinates 2) x)

private theorem torus_clmAt (p x : Torus.{u}) (hx : x ∈ (torusChart p).source) :
    (trivializationAt (Coordinates 2) (TangentSpace (Model 2)) p).continuousLinearMapAt ℝ x =
      (1 : Coordinates 2 →L[ℝ] Coordinates 2) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  exact torus_coordChange_id x p x (mem_chart_source (Coordinates 2) x) hx

private def torusMetric : Metric 2 Torus.{u} where
  inner _ := innerSL ℝ (E := Coordinates 2)
  symm _ v w := by
    change innerSL ℝ (E := Coordinates 2) v w = innerSL ℝ (E := Coordinates 2) w v
    erw [innerSL_apply_apply, innerSL_apply_apply]
    exact real_inner_comm (show Coordinates 2 from w) (show Coordinates 2 from v)
  pos _ v hv := by
    let v' : Coordinates 2 := v
    change 0 < innerSL ℝ v' v'
    rw [innerSL_apply_apply]
    exact real_inner_self_pos.2 (show v' ≠ 0 from hv)
  isVonNBounded _ := (riemannianMetricVectorSpace (Coordinates 2)).isVonNBounded 0
  contMDiff := by
    intro p
    refine (contMDiffAt_section (IB := Model 2) (n := ∞)
      (F := Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ)
      (E := fun x : Torus.{u} => TangentSpace (Model 2) x →L[ℝ] TangentSpace (Model 2) x →L[ℝ] ℝ)
      (s := fun _ => innerSL ℝ (E := Coordinates 2)) p).2 ?_
    let c : Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ := innerSL ℝ
    have hc : ContMDiffAt (Model 2) 𝓘(ℝ, Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ)
        ∞ (fun _ : Torus.{u} => c) p := contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [(torusChart p).open_source.eventually_mem
      (mem_chart_source (Coordinates 2) p)] with x hx
    rw [hom_trivializationAt_apply]
    ext v w
    simp [ContinuousLinearMap.inCoordinates, torus_clmAt p x hx, torus_symmL p x hx,
      hom_trivializationAt_apply]
    have hbase : x ∈ (trivializationAt (Coordinates 2 →L[ℝ] ℝ)
        (fun x : Torus.{u} => TangentSpace (Model 2) x →L[ℝ] ℝ) p).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx, by simp⟩
    rw [Trivialization.linearMapAt_apply, if_pos hbase, hom_trivializationAt_apply]
    simp [ContinuousLinearMap.inCoordinates, torus_symmL p x hx, c]
    rfl

private theorem circle_quotient_measure (a : ℝ) :
    MeasurePreserving ((↑) : ℝ → TorusCircle) (volume.restrict (Ioo a (a+1)))
      AddCircle.haarAddCircle := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have h := AddCircle.measurePreserving_mk 1 a
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  exact h

private theorem torus_coords_measure :
    MeasurePreserving torusCoords (volume : Measure (ℝ × ℝ)) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem torus_quotient_chart_measure (p : Torus.{u}) :
    MeasurePreserving torusQuotient (volume.restrict (torusChart p).target) torusMeasure.{u} := by
  let a := circleCut p.1.down
  let b := circleCut p.2
  let e : (ℝ × ℝ) ≃ᵐ Coordinates 2 := torusCoords.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := torus_coords_measure
  have he' : MeasurePreserving e.symm (volume.restrict (torusChart p).target)
      (volume.restrict (Ioo a (a+1) ×ˢ Ioo b (b+1))) := by
    refine ⟨e.symm.measurable, ?_⟩
    change Measure.map e.symm
      (volume.restrict (e.symm ⁻¹' (Ioo a (a+1) ×ˢ Ioo b (b+1)))) = _
    rw [← e.symm.restrict_map, he.symm.map_eq]
  have h₁ : MeasurePreserving (ULift.up : TorusCircle → ULift.{u} TorusCircle)
      AddCircle.haarAddCircle (AddCircle.haarAddCircle.map ULift.up) :=
    ⟨measurable_up, rfl⟩
  have hprod := (h₁.comp (circle_quotient_measure a)).prod (circle_quotient_measure b)
  rw [Measure.prod_restrict] at hprod
  exact hprod.comp he'

private theorem torus_chart_measure (p : Torus.{u}) :
    (torusMeasure.{u}.restrict (torusChart p).source).map (torusChart p) =
      volume.restrict (torusChart p).target := by
  have h := torus_quotient_chart_measure p
  have hm : torusMeasure.{u}.restrict (torusChart p).source = torusMeasure.{u} := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [← h.map_eq]
    apply (ae_map_iff (p := fun x => x ∈ (torusChart p).source)
      h.measurable.aemeasurable (torusChart p).open_source.measurableSet).mpr
    exact (ae_restrict_mem (torusChart p).open_target.measurableSet).mono
      (fun z hz => (torusChart p).map_target hz)
  have hc : AEMeasurable (torusChart p) (torusMeasure.{u}.restrict (torusChart p).source) :=
    (torusChart p).continuousOn.aemeasurable (torusChart p).open_source.measurableSet
  rw [hm, ← h.map_eq] at hc
  rw [hm, ← h.map_eq, hc.map_map_of_aemeasurable h.measurable.aemeasurable]
  rw [Measure.map_congr (f := (torusChart p) ∘ torusQuotient) (g := id) ?_, Measure.map_id]
  exact (ae_restrict_mem (torusChart p).open_target.measurableSet).mono
    (fun z hz => (torusChart p).right_inv hz)

private theorem torus_metric_volume : IsRiemannianVolume torusMetric.{u} torusMeasure.{u} := by
  intro p
  dsimp only
  rw [show chartAt (Coordinates 2) p = torusChart p from rfl, torus_chart_measure]
  symm
  trans (volume.restrict (torusChart p).target).withDensity (fun _ => 1)
  · apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (torusChart p).open_target.measurableSet] with z hz
    have hf := torus_symmL p ((torusChart p).symm z) ((torusChart p).map_target hz)
    rw [hf]
    have hgram :
        (fun i j => (torusMetric.{u}).inner ((torusChart p).symm z)
          ((1 : Coordinates 2 →L[ℝ] Coordinates 2) (EuclideanSpace.basisFun (Fin 2) ℝ i))
          ((1 : Coordinates 2 →L[ℝ] Coordinates 2) (EuclideanSpace.basisFun (Fin 2) ℝ j))) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      change innerSL ℝ (E := Coordinates 2)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      rw [innerSL_apply_apply, OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
    change ENNReal.ofReal (Real.sqrt (Matrix.det
      (fun i j => torusMetric.inner ((torusChart p).symm z)
        ((1 : Coordinates 2 →L[ℝ] Coordinates 2) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        ((1 : Coordinates 2 →L[ℝ] Coordinates 2) (EuclideanSpace.basisFun (Fin 2) ℝ j))))) = 1
    rw [hgram, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  · exact withDensity_one

end TorusMetric

section CircleTransport

private def mobiusA (s : ℝ) : ℂ := Real.cosh (s / 2)

private def mobiusB (s : ℝ) : ℂ := -(Real.sinh (s / 2) : ℂ)

private def mobiusDen (s : ℝ) (z : ℂ) : ℂ :=
  mobiusB s * z + mobiusA s

private def mobiusNum (s : ℝ) (z : ℂ) : ℂ :=
  mobiusA s * z + mobiusB s

private theorem mobius_det (s : ℝ) : mobiusA s ^ 2 - mobiusB s ^ 2 = 1 := by
  simp only [mobiusA, mobiusB, neg_sq]
  exact_mod_cast Real.cosh_sq_sub_sinh_sq (s/2)

private theorem mobius_den_ne (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    mobiusDen s z ≠ 0 := by
  intro he
  have h : mobiusB s * z = -(mobiusA s) := eq_neg_of_add_eq_zero_left he
  have hn := congrArg norm h
  rw [norm_mul, hz, mul_one, norm_neg] at hn
  simp only [mobiusA, mobiusB, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hn
  have hs := Real.cosh_sq_sub_sinh_sq (s / 2)
  have hsq := congrArg (fun x : ℝ => x^2) hn
  rw [sq_abs, sq_abs] at hsq
  linarith

private theorem mobius_norm_num (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mobiusNum s z‖ = ‖mobiusDen s z‖ := by
  have hh : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he : mobiusNum s z = z * conj (mobiusDen s z) := by
    simp only [mobiusNum, mobiusDen, map_add, map_mul, mobiusA, mobiusB, map_neg,
      Complex.conj_ofReal, mul_add]
    have h (a : ℂ) : z * (a * conj z) = a := by rw [← mul_left_comm, hh, mul_one]
    rw [show z * (-((Real.sinh (s / 2) : ℝ) : ℂ) * conj z) =
      -(Real.sinh (s / 2) : ℂ) from h _]
    ring
  rw [he, norm_mul, hz, one_mul, Complex.norm_conj]

private def mobiusCircle (s : ℝ) (z : Circle) : Circle :=
  ⟨mobiusNum s z / mobiusDen s z,
    mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, mobius_norm_num s (Circle.norm_coe z),
        div_self (norm_ne_zero_iff.mpr (mobius_den_ne s (Circle.norm_coe z)))]⟩

private theorem mobiusA_add (s t : ℝ) :
    mobiusA (s+t) = mobiusA s * mobiusA t + mobiusB s * mobiusB t := by
  simp only [mobiusA, mobiusB, neg_mul_neg, add_div, Real.cosh_add, Complex.ofReal_add,
    Complex.ofReal_mul]

private theorem mobiusB_add (s t : ℝ) :
    mobiusB (s+t) = mobiusA s * mobiusB t + mobiusB s * mobiusA t := by
  simp only [mobiusA, mobiusB, add_div, Real.sinh_add, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem mobius_den_comp (s t : ℝ) (z : Circle) :
    mobiusDen s (mobiusCircle t z : ℂ) * mobiusDen t z = mobiusDen (s+t) z := by
  have hne := mobius_den_ne t (Circle.norm_coe z)
  change (mobiusB s * (mobiusNum t z / mobiusDen t z) + mobiusA s) *
      mobiusDen t z = mobiusDen (s+t) z
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hne]
  unfold mobiusDen
  rw [mobiusA_add, mobiusB_add]
  simp only [mobiusNum, mobiusDen]
  ring

private theorem mobius_num_comp (s t : ℝ) (z : Circle) :
    mobiusNum s (mobiusCircle t z : ℂ) * mobiusDen t z = mobiusNum (s+t) z := by
  have hne := mobius_den_ne t (Circle.norm_coe z)
  change (mobiusA s * (mobiusNum t z / mobiusDen t z) + mobiusB s) *
      mobiusDen t z = mobiusNum (s+t) z
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hne]
  unfold mobiusNum
  rw [mobiusA_add, mobiusB_add]
  simp only [mobiusNum, mobiusDen]
  ring

private theorem mobiusCircle_add (s t : ℝ) (z : Circle) :
    mobiusCircle s (mobiusCircle t z) = mobiusCircle (s+t) z := by
  apply Subtype.ext
  change mobiusNum s (mobiusCircle t z : ℂ) / mobiusDen s (mobiusCircle t z : ℂ) =
    mobiusNum (s+t) z / mobiusDen (s+t) z
  rw [← mobius_den_comp, ← mobius_num_comp, mul_div_mul_right _ _
    (mobius_den_ne t (Circle.norm_coe z))]

private theorem mobiusCircle_zero (z : Circle) : mobiusCircle 0 z = z := by
  apply Subtype.ext
  change mobiusNum 0 z / mobiusDen 0 z = (z : ℂ)
  simp [mobiusNum, mobiusDen, mobiusA, mobiusB]

private def torusCircleHomeo : TorusCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (by norm_num)

private theorem torusCircleHomeo_coe (x : TorusCircle) :
    (torusCircleHomeo x : ℂ) = fourier 1 x := by
  rw [torusCircleHomeo, AddCircle.homeomorphCircle_apply, fourier_one]

private def weight (s : ℝ) (x : TorusCircle) : ℝ :=
  ‖mobiusDen s (fourier 1 x)‖⁻¹

private theorem weight_continuous (s : ℝ) : Continuous (weight s) :=
  ((continuous_const.mul (fourier (T := 1) 1).continuous).add continuous_const).norm.inv₀
    (fun _ => norm_ne_zero_iff.mpr (mobius_den_ne s (Circle.norm_coe _)))

private theorem weight_zero_point (s : ℝ) : weight s 0 = Real.exp (s / 2) := by
  unfold weight mobiusDen
  rw [fourier_eval_zero, mul_one]
  have h : mobiusB s + mobiusA s = (Real.exp (-(s/2)) : ℂ) := by
    rw [← Real.cosh_sub_sinh, Complex.ofReal_sub, mobiusA, mobiusB]
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv]

private def evolvedMode (t : ℝ) (m : ℤ) : C(Torus.{u}, ℂ) :=
  ⟨fun x => (weight (t*m) x.1.down : ℂ) * mode m x,
    (Complex.continuous_ofReal.comp
      ((weight_continuous (t*m)).comp (continuous_uliftDown.comp continuous_fst))).mul
      (mode m).continuous⟩

private def origin : Torus.{u} := (ULift.up 0, 0)

private theorem evolvedMode_norm_origin (m : ℕ) :
    ‖(r ^ m • evolvedMode 4 (m : ℤ) : C(Torus.{u}, ℂ)) origin‖ = Real.exp m := by
  change ‖r ^ m * ((weight (4 * (m : ℤ)) 0 : ℂ) * mode m origin)‖ = _
  rw [norm_mul, norm_mul, norm_mode, mul_one, weight_zero_point, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_pow, norm_r, ← Real.exp_nat_mul,
    ← Real.exp_add]
  push_cast
  congr 1
  ring

end CircleTransport

section TorusFourier

private def firstMode (m : ℤ) : C(Torus.{u}, ℂ) :=
  (fourier m).comp ⟨fun x : Torus.{u} => x.1.down, continuous_uliftDown.comp continuous_fst⟩

private def torusMode (m : ℤ × ℤ) : C(Torus.{u}, ℂ) :=
  firstMode m.1 * mode m.2

private theorem torusMode_eval (m : ℤ × ℤ) (x : Torus.{u}) :
    torusMode m x = fourier m.1 x.1.down * fourier m.2 x.2 := rfl

private theorem torusMode_zero : torusMode.{u} (0,0) = 1 := by
  ext x
  simp [torusMode_eval, fourier_zero]

private theorem torusMode_add (m n : ℤ × ℤ) :
    torusMode.{u} (m+n) = torusMode m * torusMode n := by
  ext x
  simp only [torusMode_eval, Prod.fst_add, Prod.snd_add, fourier_add, ContinuousMap.mul_apply]
  ring

private theorem torusMode_neg (m : ℤ × ℤ) : torusMode.{u} (-m) = star (torusMode m) := by
  ext x
  simp only [torusMode_eval, Prod.fst_neg, Prod.snd_neg, fourier_neg]
  exact (map_mul conj _ _).symm

private def torusFourierAlgebra : StarSubalgebra ℂ C(Torus.{u}, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range torusMode.{u})
  star_mem' := by
    change Algebra.adjoin ℂ (range torusMode.{u}) ≤
      star (Algebra.adjoin ℂ (range torusMode.{u}))
    apply Algebra.adjoin_le
    rintro _ ⟨m, rfl⟩
    exact Algebra.subset_adjoin ⟨-m, torusMode_neg m⟩

private theorem torusFourierAlgebra_span :
    torusFourierAlgebra.{u}.toSubalgebra.toSubmodule =
      Submodule.span ℂ (range torusMode.{u}) := by
  apply Algebra.adjoin_eq_span_of_subset
  have hclosure : (Submonoid.closure (range torusMode.{u}) : Set C(Torus.{u}, ℂ)) ⊆
      range torusMode.{u} := by
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨(0,0), torusMode_zero⟩ ?_ hx
    rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n, torusMode_add m n⟩
  exact hclosure.trans Submodule.subset_span

private theorem torusFourierAlgebra_separates : torusFourierAlgebra.{u}.SeparatesPoints := by
  intro x y hxy
  by_cases h : x.1.down = y.1.down
  · have h₂ : x.2 ≠ y.2 := fun he => hxy (Prod.ext (ULift.ext _ _ h) he)
    refine ⟨_, ⟨torusMode (0,1), Algebra.subset_adjoin ⟨(0,1), rfl⟩, rfl⟩, ?_⟩
    simp only [torusMode_eval, fourier_zero, one_mul, ← torusCircleHomeo_coe]
    exact fun he => h₂ (torusCircleHomeo.injective (Subtype.ext he))
  · refine ⟨_, ⟨torusMode (1,0), Algebra.subset_adjoin ⟨(1,0), rfl⟩, rfl⟩, ?_⟩
    simp only [torusMode_eval, fourier_zero, mul_one, ← torusCircleHomeo_coe]
    exact fun he => h (torusCircleHomeo.injective (Subtype.ext he))

private theorem torusMode_span_dense :
    (Submodule.span ℂ (range torusMode.{u})).topologicalClosure = ⊤ := by
  rw [← torusFourierAlgebra_span]
  exact congrArg (fun A : StarSubalgebra ℂ C(Torus.{u}, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      torusFourierAlgebra torusFourierAlgebra_separates)

private def torusModeL2 (m : ℤ × ℤ) : Hilbert torusMeasure.{u} :=
  ContinuousMap.toLp 2 torusMeasure.{u} ℂ (torusMode m)

private theorem torusModeL2_span_dense :
    (Submodule.span ℂ (range torusModeL2.{u})).topologicalClosure = ⊤ := by
  convert!
    (ContinuousMap.toLp_denseRange ℂ torusMeasure.{u} ℂ (p := 2) (by simp)).topologicalClosure_map_submodule
      torusMode_span_dense
  rw [Submodule.map_span]
  unfold torusModeL2
  rw [range_comp']
  rfl

end TorusFourier


section TorusDifferentialOperator

private theorem torus_chart_quotient_translation (p : Torus.{u}) {z : Coordinates 2}
    (hz : torusQuotient z ∈ (torusChart p).source) :
    (fun w => torusChart p (torusQuotient w)) =ᶠ[nhds z]
      (fun w => w + (torusChart p (torusQuotient z) - z)) := by
  let a := circleCut p.1.down
  let b := circleCut p.2
  let e := torusCoords.symm
  have h₁ : ((e z).1 : TorusCircle) ∈ (circleChart a).source := hz.1
  have h₂ : ((e z).2 : TorusCircle) ∈ (circleChart b).source := hz.2
  have h₁' := (circle_chart_translation a h₁).comp_tendsto
    (e.continuous.fst.continuousAt (x := z))
  have h₂' := (circle_chart_translation b h₂).comp_tendsto
    (e.continuous.snd.continuousAt (x := z))
  filter_upwards [h₁', h₂'] with w hw₁ hw₂
  change circleChart a ((e w).1 : TorusCircle) =
    (e w).1 + (circleChart a ((e z).1 : TorusCircle) - (e z).1) at hw₁
  change circleChart b ((e w).2 : TorusCircle) =
    (e w).2 + (circleChart b ((e z).2 : TorusCircle) - (e z).2) at hw₂
  let F := fun w : Coordinates 2 =>
    (circleChart a ((e w).1 : TorusCircle), circleChart b ((e w).2 : TorusCircle))
  have he : F w = e w + (F z - e z) := Prod.ext hw₁ hw₂
  change torusCoords (F w) = w + (torusCoords (F z) - z)
  rw [he, map_add, map_sub]
  simp [e]

private theorem torus_smooth_lift (f : SmoothFunction 2 Torus.{u}) :
    ContDiff ℝ ∞ (fun z => f (torusQuotient z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p : Torus.{u} := torusQuotient z
  let c := torusChart p
  have hp : p ∈ c.source := mem_chart_source (Coordinates 2) p
  have hf := (contMDiff_iff.mp f.contMDiff).2 p 0
  have hf' : ContDiffOn ℝ ∞ (fun w => f (torusQuotient w)) c.target := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
      preimage_univ, inter_univ, extChartAt_target, (Model 2).range_eq_univ, inter_univ] at hf
    exact hf
  have hg : ContDiffAt ℝ ∞ (fun w => f (torusQuotient w)) (c p) :=
    hf'.contDiffAt (c.open_target.mem_nhds (c.map_source hp))
  have he : z + (c p - z) = c p := by abel
  have ht : ContDiffAt ℝ ∞ (fun w : Coordinates 2 => w + (c p - z)) z :=
    contDiffAt_id.add contDiffAt_const
  have ht' : ContDiffAt ℝ ∞ (fun w : Coordinates 2 => w + (c p - z)) z := ht
  have hg' : ContDiffAt ℝ ∞ (fun w => f (torusQuotient w)) (z + (c p - z)) :=
    he.symm ▸ hg
  have hq : Continuous (torusQuotient.{u}) :=
    ((continuous_uliftUp.comp ((AddCircle.continuous_mk' 1).comp continuous_fst)).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd)).comp torusCoords.symm.continuous
  apply (hg'.comp z ht').congr_of_eventuallyEq
  filter_upwards [torus_chart_quotient_translation p hp,
    hq.continuousAt.eventually (c.open_source.eventually_mem hp)] with w hw hw'
  change f (torusQuotient w) = f (torusQuotient (w + (c p - z)))
  rw [← hw]
  exact congrArg f (c.left_inv hw').symm

private theorem torus_quotient_shift {a b : Coordinates 2}
    (h : torusQuotient.{u} a = torusQuotient.{u} b) (w : Coordinates 2) :
    torusQuotient.{u} (w + (b-a)) = torusQuotient.{u} w := by
  have hf := congrArg (fun p : Torus.{u} => p.1.down) h
  have hs := congrArg (fun p : Torus.{u} => p.2) h
  apply Prod.ext
  · apply ULift.ext
    change (((torusCoords.symm (w + (b-a))).1 : ℝ) : TorusCircle) = _
    change (((torusCoords.symm a).1 : ℝ) : TorusCircle) =
      (((torusCoords.symm b).1 : ℝ) : TorusCircle) at hf
    rw [map_add, map_sub, Prod.fst_add, Prod.fst_sub, AddCircle.coe_add, AddCircle.coe_sub,
      hf, sub_self, add_zero]
    rfl
  · change (((torusCoords.symm (w + (b-a))).2 : ℝ) : TorusCircle) = _
    change (((torusCoords.symm a).2 : ℝ) : TorusCircle) =
      (((torusCoords.symm b).2 : ℝ) : TorusCircle) at hs
    rw [map_add, map_sub, Prod.snd_add, Prod.snd_sub, AddCircle.coe_add, AddCircle.coe_sub,
      hs, sub_self, add_zero]
    rfl

private def transportCoefficient (j : Fin 3) (indices : Fin j.val → Fin 2)
    (x : Torus.{u}) : ℂ :=
  if j.val = 1 ∧ ∀ i, indices i = 1 then
    -((fourier 1 x.1.down).re : ℝ) / (4 * Real.pi)
  else if j.val = 2 ∧ ∀ i, (indices i).val = i.val then
    -((fourier 1 x.1.down).im : ℝ) / (4 * Real.pi ^ 2)
  else 0

private theorem transportCoefficient_smooth (j : Fin 3) (indices : Fin j.val → Fin 2) :
    ContDiff ℝ ∞ (transportCoefficient j indices ∘ torusQuotient.{u}) := by
  have h : ContDiff ℝ ∞ (fun z : Coordinates 2 => fourier 1 ((torusCoords.symm z).1 : TorusCircle)) := by
    simp_rw [fourier_coe_apply]
    have h' : ContDiff ℝ ∞ (fun z : Coordinates 2 => ((torusCoords.symm z).1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (torusCoords.symm.contDiff.fst)
    exact Complex.contDiff_exp.comp (((contDiff_const.mul h').div_const (1 : ℂ)))
  simp only [Function.comp_def, transportCoefficient]
  split_ifs
  · exact ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp h)).neg).div_const _
  · exact ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp h)).neg).div_const _
  · exact contDiff_const

private def transportLift (f : SmoothFunction 2 Torus.{u}) (z : Coordinates 2) : ℂ :=
  ∑ j : Fin 3, ∑ indices : Fin j.val → Fin 2,
    transportCoefficient j indices (torusQuotient.{u} z) *
      iteratedFDeriv ℝ j.val (fun w => f (torusQuotient w)) z
        (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (indices i))

private theorem transportLift_periodic (f : SmoothFunction 2 Torus.{u}) {a b : Coordinates 2}
    (h : torusQuotient.{u} a = torusQuotient.{u} b) : transportLift f a = transportLift f b := by
  have he : (fun w => f (torusQuotient (w + (b-a)))) = fun w => f (torusQuotient w) :=
    funext (fun w => congrArg f (torus_quotient_shift h w))
  have hs (j : ℕ) : iteratedFDeriv ℝ j (fun w => f (torusQuotient w)) a =
      iteratedFDeriv ℝ j (fun w => f (torusQuotient w)) b := by
    conv_rhs => rw [show b = a + (b-a) by abel, ← iteratedFDeriv_comp_add_right, he]
  simp only [transportLift, h, hs]

private theorem transportLift_smooth (f : SmoothFunction 2 Torus.{u}) :
    ContDiff ℝ ∞ (transportLift f) := by
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro indices _
  apply (transportCoefficient_smooth.{u} j indices).mul
  have h (i : ℕ) : ((⊤ : ℕ∞) : WithTop ℕ∞) + (i : WithTop ℕ∞) =
      ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    induction i with
    | zero => simp
    | succ i hi => rw [Nat.cast_succ, ← add_assoc, hi, ENat.coe_top_add_one]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j.val => Coordinates 2) ℂ
    (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (indices i))).contDiff.comp
      ((torus_smooth_lift f).iteratedFDeriv_right (m := ∞) (i := j.val) (by
        exact (h j.val).le))

private def torusRepresentative (p : Torus.{u}) : Coordinates 2 :=
  (torusQuotient_surjective p).choose

private theorem torusRepresentative_spec (p : Torus.{u}) :
    torusQuotient (torusRepresentative p) = p :=
  (torusQuotient_surjective p).choose_spec

private def transportDifferential (f : SmoothFunction 2 Torus.{u}) :
    SmoothFunction 2 Torus.{u} :=
  ⟨fun p => transportLift f (torusRepresentative p), by
    apply smooth_of_torus_lift
    convert transportLift_smooth f using 1
    exact funext (fun z => transportLift_periodic f (torusRepresentative_spec (torusQuotient z)))⟩

private theorem transportDifferential_isDifferentialOperator :
    IsDifferentialOperator (transportDifferential.{u}) := by
  refine ⟨2, fun p => ⟨fun j indices => transportCoefficient j indices ∘ torusQuotient.{u},
    fun j indices => (transportCoefficient_smooth j indices).contDiffOn, ?_⟩⟩
  intro f z hz
  change transportLift f (torusRepresentative (torusQuotient z)) = transportLift f z
  exact transportLift_periodic f (torusRepresentative_spec (torusQuotient z))

end TorusDifferentialOperator

section WeightedCircleFlow

private def circleFlow (t : ℝ) (x : TorusCircle) : TorusCircle :=
  torusCircleHomeo.symm (mobiusCircle t (torusCircleHomeo x))

private theorem circleFlow_zero (x : TorusCircle) : circleFlow 0 x = x := by
  simp [circleFlow, mobiusCircle_zero]

private theorem circleFlow_add (s t : ℝ) (x : TorusCircle) :
    circleFlow s (circleFlow t x) = circleFlow (s+t) x := by
  simp only [circleFlow, Homeomorph.apply_symm_apply, mobiusCircle_add]

private theorem circleFlow_continuous : Continuous (Function.uncurry circleFlow) := by
  have hz : Continuous (fun p : ℝ × TorusCircle => (torusCircleHomeo p.2 : ℂ)) :=
    continuous_subtype_val.comp (torusCircleHomeo.continuous.comp continuous_snd)
  have ha : Continuous (fun p : ℝ × TorusCircle => mobiusA p.1) :=
    Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_fst.div_const _))
  have hb : Continuous (fun p : ℝ × TorusCircle => mobiusB p.1) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (continuous_fst.div_const _))).neg
  apply torusCircleHomeo.symm.continuous.comp
  apply Continuous.subtype_mk
  exact ((ha.mul hz).add hb).div ((hb.mul hz).add ha)
    (fun p => mobius_den_ne p.1 (Circle.norm_coe (torusCircleHomeo p.2)))

private theorem weight_zero (x : TorusCircle) : weight 0 x = 1 := by
  simp [weight, mobiusDen, mobiusA, mobiusB]

private theorem weight_add (s t : ℝ) (x : TorusCircle) :
    weight s (circleFlow t x) * weight t x = weight (s+t) x := by
  simp only [weight, ← torusCircleHomeo_coe, circleFlow, Homeomorph.apply_symm_apply]
  rw [← mul_inv, ← norm_mul, mobius_den_comp]

set_option maxHeartbeats 1000000 in
private def weightedCircleFlow (s : ℝ) (f : C(TorusCircle, ℂ)) : C(TorusCircle, ℂ) :=
  ⟨fun x => (weight s x : ℂ) * f (circleFlow s x),
    by
      have h : Continuous (circleFlow s) := by
        change Continuous ((Function.uncurry circleFlow) ∘ (fun x : TorusCircle => (s, x)))
        exact circleFlow_continuous.comp (continuous_const.prodMk continuous_id)
      have hw : Continuous (fun x : TorusCircle => (weight s x : ℂ)) :=
        Complex.continuous_ofReal.comp (weight_continuous s)
      have hf : Continuous (fun x : TorusCircle => f (circleFlow s x)) := f.continuous.comp h
      exact hw.mul hf⟩

private theorem weightedCircleFlow_zero (f : C(TorusCircle, ℂ)) :
    weightedCircleFlow 0 f = f := by
  ext x
  change (weight 0 x : ℂ) * f (circleFlow 0 x) = _
  rw [weight_zero, circleFlow_zero, Complex.ofReal_one, one_mul]

private theorem weightedCircleFlow_add (s t : ℝ) (f : C(TorusCircle, ℂ)) :
    weightedCircleFlow (s+t) f = weightedCircleFlow s (weightedCircleFlow t f) := by
  ext x
  change (weight (s+t) x : ℂ) * f (circleFlow (s+t) x) =
    (weight s x : ℂ) * ((weight t (circleFlow s x) : ℂ) * f (circleFlow t (circleFlow s x)))
  rw [circleFlow_add, add_comm t s, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (weight s x),
    weight_add, add_comm t s]

end WeightedCircleFlow

section MobiusJacobian

private theorem mobiusNum_eq_mul_conj (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    mobiusNum s z = z * conj (mobiusDen s z) := by
  have hh : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  simp only [mobiusNum, mobiusDen, map_add, map_mul, mobiusA, mobiusB, map_neg,
    Complex.conj_ofReal, mul_add]
  have h (a : ℂ) : z * (a * conj z) = a := by rw [← mul_left_comm, hh, mul_one]
  rw [show z * (-((Real.sinh (s / 2) : ℝ) : ℂ) * conj z) =
    -(Real.sinh (s / 2) : ℂ) from h _]
  ring

private def complexFlow (s : ℝ) (z : ℂ) : ℂ := mobiusNum s z / mobiusDen s z

private theorem complexFlow_hasDerivAt (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    HasDerivAt (complexFlow s) ((mobiusDen s z ^ 2)⁻¹) z := by
  have hn : HasDerivAt (mobiusNum s) (mobiusA s) z := by
    change HasDerivAt (fun w : ℂ => mobiusA s * w + mobiusB s) _ z
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (𝕜 := ℂ) z).const_mul (mobiusA s)).add_const (mobiusB s))
  have hd : HasDerivAt (mobiusDen s) (mobiusB s) z := by
    change HasDerivAt (fun w : ℂ => mobiusB s * w + mobiusA s) _ z
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (𝕜 := ℂ) z).const_mul (mobiusB s)).add_const (mobiusA s))
  have h := hn.div hd (mobius_den_ne s hz)
  have he : mobiusA s * mobiusDen s z - mobiusNum s z * mobiusB s = 1 := by
    unfold mobiusDen mobiusNum
    linear_combination mobius_det s
  change HasDerivAt (complexFlow s) _ z at h
  simpa only [he, one_div] using h

private theorem circle_character_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier 1 (y : TorusCircle))
      ((2 * Real.pi * Complex.I) * fourier 1 (x : TorusCircle)) x := by
  simpa only [Int.cast_one, mul_one, Complex.ofReal_one, div_one] using hasDerivAt_fourier 1 1 x

set_option maxHeartbeats 2000000 in
private theorem complexFlow_circle_logDeriv (s x : ℝ) (hslit :
    complexFlow s (fourier 1 (x : TorusCircle)) ∈ Complex.slitPlane) :
    HasDerivAt (fun y : ℝ => Complex.log (complexFlow s (fourier 1 (y : TorusCircle))))
      ((2 * Real.pi * Complex.I) * ((weight s (x : TorusCircle) ^ 2 : ℝ) : ℂ)) x := by
  let z := fourier 1 (x : TorusCircle)
  let d := mobiusDen s z
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hd : d ≠ 0 := mobius_den_ne s hz
  have hc : conj d ≠ 0 := (map_ne_zero _).mpr hd
  have hf := ((complexFlow_hasDerivAt s hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    x (circle_character_hasDerivAt x)
  have hfe : HasDerivAt (fun y : ℝ => complexFlow s (fourier 1 (y : TorusCircle)))
      (((d ^ 2)⁻¹ : ℂ) * ((2 * Real.pi * Complex.I) * z)) x := by
    simpa only [Function.comp_def, HasDerivAt.hasFDerivAt,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm] using hf
  have hl := hfe.clog_real hslit
  change HasDerivAt _ ((d ^ 2)⁻¹ * ((2 * Real.pi * Complex.I) * z) / complexFlow s z) x at hl
  have hq : complexFlow s z = z * conj d / d := by
    rw [complexFlow, mobiusNum_eq_mul_conj s hz]
  have hh : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : (d ^ 2)⁻¹ * ((2 * Real.pi * Complex.I) * z) / complexFlow s z =
      (2 * Real.pi * Complex.I) * ((weight s (x : TorusCircle) ^ 2 : ℝ) : ℂ) := by
    rw [hq]
    change _ = _ * (((‖d‖⁻¹ ^ 2 : ℝ)) : ℂ)
    rw [inv_pow, Complex.ofReal_inv, ← hh]
    field_simp [hd, hc, hz']
  rwa [he] at hl

private def realFlow (s x : ℝ) : ℝ :=
  (Complex.log (complexFlow s (fourier 1 (x : TorusCircle)))).im / (2 * Real.pi)

private theorem realFlow_hasDerivAt (s x : ℝ) (hx :
    complexFlow s (fourier 1 (x : TorusCircle)) ∈ Complex.slitPlane) :
    HasDerivAt (realFlow s) (weight s (x : TorusCircle) ^ 2) x := by
  have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    (complexFlow_circle_logDeriv s x hx)).div_const (2 * Real.pi)
  change HasDerivAt (realFlow s)
    ((Complex.imCLM ((2 * Real.pi * Complex.I) * ((weight s (x : TorusCircle) ^ 2 : ℝ) : ℂ))) /
      (2 * Real.pi)) x at h
  have he : Complex.imCLM ((2 * Real.pi * Complex.I) * ((weight s (x : TorusCircle) ^ 2 : ℝ) : ℂ)) =
      2 * Real.pi * weight s (x : TorusCircle) ^ 2 := by
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, sub_zero, Complex.ofReal_ofNat]
    norm_num
  rwa [he, mul_comm (2 * Real.pi), mul_div_cancel_right₀ _
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at h

end MobiusJacobian

section CircleChangeOfVariables

private def flowInterval : Set ℝ := Ioo (-(1/2 : ℝ)) (1/2)

private theorem circleFlow_coe (s : ℝ) (x : TorusCircle) :
    (torusCircleHomeo (circleFlow s x) : ℂ) = complexFlow s (fourier 1 x) := by
  rw [circleFlow, Homeomorph.apply_symm_apply, ← torusCircleHomeo_coe]
  rfl

private theorem fourier_cut : fourier 1 ((-(1/2 : ℝ)) : TorusCircle) = -1 := by
  change fourier 1 (((↑) : ℝ → TorusCircle) (-(1/2 : ℝ))) = -1
  rw [fourier_coe_apply]
  have he : (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (((↑) : ℝ → ℂ) (-(1/2 : ℝ))) / (1 : ℝ)) =
      -(Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem circleFlow_fixed_cut (s : ℝ) :
    circleFlow s ((-(1/2 : ℝ)) : TorusCircle) = ((-(1/2 : ℝ)) : TorusCircle) := by
  apply torusCircleHomeo.injective
  apply Subtype.ext
  rw [circleFlow_coe, torusCircleHomeo_coe, fourier_cut]
  unfold complexFlow mobiusNum mobiusDen
  have hn := mobius_den_ne s (z := -1) (by simp)
  unfold mobiusDen at hn
  apply (div_eq_iff hn).mpr
  ring

private theorem circleFlow_avoids_cut (s : ℝ) {x : TorusCircle}
    (hx : x ≠ ((-(1/2 : ℝ)) : TorusCircle)) :
    circleFlow s x ≠ ((-(1/2 : ℝ)) : TorusCircle) := by
  intro he
  have h := congrArg (circleFlow (-s)) he
  rw [circleFlow_add, neg_add_cancel, circleFlow_zero, circleFlow_fixed_cut] at h
  exact hx h

private theorem circleFlow_not_slit (s x : ℝ) (hx : x ∈ flowInterval) :
    complexFlow s (fourier 1 (x : TorusCircle)) ∈ Complex.slitPlane := by
  have hsource : (x : TorusCircle) ∈ (circleChart (-(1/2 : ℝ))).source := by
    apply (circleChart (-(1/2 : ℝ))).map_target
    change x ∈ Ioo (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)
    rwa [show -(1/2 : ℝ)+1 = 1/2 by ring]
  have h := circleFlow_avoids_cut s hsource
  rw [← circleFlow_coe, Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)⟩
  intro he
  apply h
  apply torusCircleHomeo.injective
  rw [← Circle.exp_arg (torusCircleHomeo (circleFlow s (x : TorusCircle))), he]
  apply Subtype.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, torusCircleHomeo_coe, fourier_cut]

private theorem realFlow_coe (s x : ℝ) :
    (realFlow s x : TorusCircle) = circleFlow s (x : TorusCircle) := by
  apply torusCircleHomeo.injective
  apply Subtype.ext
  rw [torusCircleHomeo_coe, fourier_coe_apply]
  let z := torusCircleHomeo (circleFlow s (x : TorusCircle))
  have he := congrArg (fun y : Circle => (y : ℂ)) (Circle.exp_arg z)
  rw [Circle.coe_exp] at he
  rw [← he]
  congr 1
  simp only [realFlow, Complex.log_im, ← circleFlow_coe, z, Int.cast_one, mul_one, div_one,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [Real.pi_ne_zero]

private theorem realFlow_maps (s : ℝ) : MapsTo (realFlow s) flowInterval flowInterval := by
  intro x hx
  have hs := (Complex.mem_slitPlane_iff_arg.mp (circleFlow_not_slit s x hx)).1
  have hlo := Complex.neg_pi_lt_arg (complexFlow s (fourier 1 (x : TorusCircle)))
  have hhi := lt_of_le_of_ne (Complex.arg_le_pi (complexFlow s (fourier 1 (x : TorusCircle)))) hs
  change -(1/2 : ℝ) < realFlow s x ∧ realFlow s x < 1/2
  simp only [realFlow, Complex.log_im]
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    linarith
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

private theorem realFlow_inj (s : ℝ) : InjOn (realFlow s) flowInterval := by
  intro x hx y hy he
  apply (circleChart (-(1/2 : ℝ))).symm.injOn
  · change x ∈ Ioo (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)
    rwa [show -(1/2 : ℝ)+1 = 1/2 by ring]
  · change y ∈ Ioo (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)
    rwa [show -(1/2 : ℝ)+1 = 1/2 by ring]
  · have hc := congrArg (fun w : ℝ => circleFlow (-s) (w : TorusCircle)) he
    change (x : TorusCircle) = (y : TorusCircle)
    simpa only [realFlow_coe, circleFlow_add, neg_add_cancel, circleFlow_zero] using hc

private theorem realFlow_image (s : ℝ) : realFlow s '' flowInterval = flowInterval := by
  apply (realFlow_maps s).image_subset.antisymm
  intro x hx
  refine ⟨realFlow (-s) x, realFlow_maps _ hx, ?_⟩
  apply (circleChart (-(1/2 : ℝ))).symm.injOn
  · change realFlow s (realFlow (-s) x) ∈ Ioo (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)
    rw [show -(1/2 : ℝ)+1 = 1/2 by ring]
    exact realFlow_maps s (realFlow_maps (-s) hx)
  · change x ∈ Ioo (-(1/2 : ℝ)) (-(1/2 : ℝ)+1)
    rwa [show -(1/2 : ℝ)+1 = 1/2 by ring]
  · change (realFlow s (realFlow (-s) x) : TorusCircle) = (x : TorusCircle)
    rw [realFlow_coe, realFlow_coe, circleFlow_add, add_neg_cancel, circleFlow_zero]

private theorem weightedCircleFlow_integral_sq (s : ℝ) (f : C(TorusCircle, ℂ)) :
    (∫ x, ‖weightedCircleFlow s f x‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) =
      ∫ x, ‖f x‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance) := by
  have hq : MeasurePreserving ((↑) : ℝ → TorusCircle) (volume.restrict flowInterval)
      (@AddCircle.haarAddCircle 1 inferInstance) := by
    have h := circle_quotient_measure (-(1/2 : ℝ))
    rw [show -(1/2 : ℝ)+1 = 1/2 by ring] at h
    exact h
  rw [← hq.map_eq]
  have hmap (g : C(TorusCircle, ℂ)) :
      (∫ x : TorusCircle, ‖g x‖ ^ 2 ∂Measure.map ((↑) : ℝ → TorusCircle)
        (volume.restrict flowInterval)) =
      ∫ x in flowInterval, ‖g (x : TorusCircle)‖ ^ 2 := by
    apply integral_map hq.measurable.aemeasurable
    exact (g.continuous.norm.pow 2).aestronglyMeasurable
  rw [hmap (weightedCircleFlow s f), hmap f]
  have hI : MeasurableSet flowInterval := measurableSet_Ioo
  have hi := integral_image_eq_integral_abs_deriv_smul
    hI
    (fun x hx => (realFlow_hasDerivAt s x (circleFlow_not_slit s x hx)).hasDerivWithinAt)
    (realFlow_inj s) (fun x : ℝ => ‖f (x : TorusCircle)‖ ^ 2)
  rw [realFlow_image s] at hi
  rw [hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change ‖(weight s (x : TorusCircle) : ℂ) * f (circleFlow s (x : TorusCircle))‖ ^ 2 =
    |weight s (x : TorusCircle) ^ 2| • ‖f (realFlow s x : TorusCircle)‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    abs_of_nonneg (sq_nonneg _), realFlow_coe, smul_eq_mul]

end CircleChangeOfVariables


section TorusUnitary

private abbrev circleMeasure : Measure TorusCircle := @AddCircle.haarAddCircle 1 inferInstance
private abbrev CircleL2 := Hilbert circleMeasure

private def circleToL2 : C(TorusCircle, ℂ) →ₗ[ℂ] CircleL2 :=
  (ContinuousMap.toLp 2 circleMeasure ℂ).toLinearMap

private theorem circleToL2_dense : DenseRange circleToL2 :=
  ContinuousMap.toLp_denseRange ℂ circleMeasure ℂ (p := 2) (by simp)

private theorem continuousMap_norm_sq (μ : Measure TorusCircle) [IsFiniteMeasure μ]
    (f : C(TorusCircle, ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : inner ℂ (ContinuousMap.toLp 2 μ ℂ f) (ContinuousMap.toLp 2 μ ℂ f) =
      (↑(∫ x, ‖f x‖ ^ 2 ∂μ) : ℂ) := by
    rw [ContinuousMap.inner_toLp, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with x
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).trans (by push_cast; rfl)
  rw [inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖ContinuousMap.toLp 2 μ ℂ f‖)^2 = _ at h
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h

private def weightedCircleEquiv (s : ℝ) : C(TorusCircle, ℂ) ≃ₗ[ℂ] C(TorusCircle, ℂ) where
  toFun := weightedCircleFlow s
  invFun := weightedCircleFlow (-s)
  left_inv f := by rw [← weightedCircleFlow_add, neg_add_cancel, weightedCircleFlow_zero]
  right_inv f := by rw [← weightedCircleFlow_add, add_neg_cancel, weightedCircleFlow_zero]
  map_add' f g := by
    ext x
    exact mul_add _ _ _
  map_smul' c f := by
    ext x
    change _ * (c * _) = c * (_ * _)
    ring

private theorem circle_flow_norm (s : ℝ) (f : C(TorusCircle, ℂ)) :
    ‖circleToL2 (weightedCircleEquiv s f)‖ = ‖circleToL2 f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖ContinuousMap.toLp 2 circleMeasure ℂ (weightedCircleFlow s f)‖ ^ 2 =
    ‖ContinuousMap.toLp 2 circleMeasure ℂ f‖ ^ 2
  rw [continuousMap_norm_sq, continuousMap_norm_sq, weightedCircleFlow_integral_sq]

private def circleUnitary (s : ℝ) : CircleL2 ≃ₗᵢ[ℂ] CircleL2 :=
  (weightedCircleEquiv s).extendOfIsometry circleToL2 circleToL2 circleToL2_dense
    circleToL2_dense (circle_flow_norm s)

private theorem circleUnitary_toL2 (s : ℝ) (f : C(TorusCircle, ℂ)) :
    circleUnitary s (circleToL2 f) = circleToL2 (weightedCircleFlow s f) := by
  rw [circleUnitary, LinearEquiv.extendOfIsometry_apply]
  exact LinearMap.extendOfNorm_eq circleToL2_dense ⟨1, by simp [circle_flow_norm]⟩ f

private theorem circleUnitary_zero (f : CircleL2) : circleUnitary 0 f = f := by
  refine circleToL2_dense.induction_on f (isClosed_eq (circleUnitary 0).continuous continuous_id) ?_
  intro g
  rw [circleUnitary_toL2, weightedCircleFlow_zero]

private theorem circleUnitary_add (s t : ℝ) (f : CircleL2) :
    circleUnitary (s+t) f = circleUnitary s (circleUnitary t f) := by
  refine circleToL2_dense.induction_on f (isClosed_eq (circleUnitary (s+t)).continuous
      ((circleUnitary s).continuous.comp (circleUnitary t).continuous)) ?_
  intro g
  rw [circleUnitary_toL2, circleUnitary_toL2, circleUnitary_toL2, weightedCircleFlow_add]

private def modeProduct (m : ℤ) (f : C(TorusCircle, ℂ)) : C(Torus.{u}, ℂ) :=
  ⟨fun x => f x.1.down * fourier m x.2,
    (f.continuous.comp (continuous_uliftDown.comp continuous_fst)).mul
      ((fourier m).continuous.comp continuous_snd)⟩

private def modeProductL2 (m : ℤ) : C(TorusCircle, ℂ) →ₗ[ℂ] Hilbert torusMeasure.{u} :=
  (ContinuousMap.toLp 2 torusMeasure.{u} ℂ).toLinearMap.comp
    (show C(TorusCircle, ℂ) →ₗ[ℂ] C(Torus.{u}, ℂ) from {
      toFun := modeProduct m
      map_add' f g := by ext x; exact add_mul _ _ _
      map_smul' c f := by ext x; exact (mul_assoc c (f x.1.down) (fourier m x.2)) })

private theorem modeProduct_inner (m n : ℤ) (f g : C(TorusCircle, ℂ)) :
    inner ℂ (modeProductL2.{u} m f) (modeProductL2 n g) =
      inner ℂ (circleToL2 f) (circleToL2 g) * (if m = n then 1 else 0) := by
  change inner ℂ (ContinuousMap.toLp 2 torusMeasure.{u} ℂ (modeProduct.{u} m f))
    (ContinuousMap.toLp 2 torusMeasure.{u} ℂ (modeProduct.{u} n g)) = _
  rw [ContinuousMap.inner_toLp]
  have h (p : Torus.{u}) :
      modeProduct n g p * conj (modeProduct m f p) =
      (g p.1.down * conj (f p.1.down)) * (fourier n p.2 * conj (fourier m p.2)) := by
    change (g p.1.down * fourier n p.2) * conj (f p.1.down * fourier m p.2) = _
    rw [map_mul]
    ring
  simp_rw [h]
  rw [torusMeasure]
  rw [integral_prod_mul (fun x : ULift.{u} TorusCircle => g x.down * conj (f x.down))
    (fun y : TorusCircle => fourier n y * conj (fourier m y))]
  have hm : (∫ x : ULift.{u} TorusCircle, g x.down * conj (f x.down)
      ∂circleMeasure.map ULift.up) = ∫ x, g x * conj (f x) ∂circleMeasure :=
    integral_map continuous_uliftUp.measurable.aemeasurable
      ((g.continuous.mul (Complex.continuous_conj.comp f.continuous)).comp
        continuous_uliftDown).aestronglyMeasurable
  rw [hm, ← ContinuousMap.inner_toLp, ← ContinuousMap.inner_toLp]
  exact congrArg (_ * ·) (orthonormal_iff_ite.mp (@orthonormal_fourier 1 inferInstance) m n)

private theorem modeProduct_norm (m : ℤ) (f : C(TorusCircle, ℂ)) :
    ‖modeProductL2.{u} m f‖ = ‖circleToL2 f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : inner ℂ (modeProductL2.{u} m f) (modeProductL2 m f) =
      inner ℂ (circleToL2 f) (circleToL2 f) := by
    simpa only [ite_true, eq_self, mul_one] using modeProduct_inner.{u} m m f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖modeProductL2.{u} m f‖)^2 = (Complex.ofReal ‖circleToL2 f‖)^2 at h
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h

private def modeEmbeddingCLM (m : ℤ) : CircleL2 →L[ℂ] Hilbert torusMeasure.{u} :=
  (modeProductL2 m).extendOfNorm circleToL2

private theorem modeEmbeddingCLM_toL2 (m : ℤ) (f : C(TorusCircle, ℂ)) :
    modeEmbeddingCLM.{u} m (circleToL2 f) = modeProductL2 m f :=
  LinearMap.extendOfNorm_eq circleToL2_dense ⟨1, by simp [modeProduct_norm]⟩ f

private def modeEmbedding (m : ℤ) : CircleL2 →ₗᵢ[ℂ] Hilbert torusMeasure.{u} where
  toLinearMap := (modeEmbeddingCLM m).toLinearMap
  norm_map' := by
    intro x
    change ‖modeEmbeddingCLM.{u} m x‖ = ‖x‖
    refine circleToL2_dense.induction_on x
      (isClosed_eq ((modeEmbeddingCLM.{u} m).continuous.norm) continuous_norm) ?_
    intro g
    rw [modeEmbeddingCLM_toL2, modeProduct_norm]

private theorem modeEmbedding_toL2 (m : ℤ) (f : C(TorusCircle, ℂ)) :
    modeEmbedding.{u} m (circleToL2 f) = modeProductL2 m f :=
  modeEmbeddingCLM_toL2 m f

private theorem modeEmbedding_orthogonal :
    OrthogonalFamily ℂ (fun _ : ℤ => CircleL2) (modeEmbedding.{u}) := by
  intro m n hmn x y
  refine circleToL2_dense.induction_on₂ ?_ ?_ x y
  · exact isClosed_eq (((modeEmbedding.{u} m).continuous.comp continuous_fst).inner
      ((modeEmbedding.{u} n).continuous.comp continuous_snd)) continuous_const
  · intro f g
    rw [modeEmbedding_toL2, modeEmbedding_toL2, modeProduct_inner, if_neg hmn, mul_zero]

private theorem modeProduct_fourier (m : ℤ × ℤ) :
    modeProductL2.{u} m.2 (fourier m.1) = torusModeL2 m := by rfl

private theorem torusHilbertSum :
    IsHilbertSum ℂ (fun _ : ℤ => CircleL2) (modeEmbedding.{u}) := by
  apply IsHilbertSum.mk modeEmbedding_orthogonal
  rw [← torusModeL2_span_dense.{u}]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  apply Submodule.mem_iSup_of_mem m.2
  exact ⟨circleToL2 (fourier m.1), (modeEmbedding_toL2 m.2 _).trans (modeProduct_fourier m)⟩

private def torusDecomp : Hilbert torusMeasure.{u} ≃ₗᵢ[ℂ] lp (fun _ : ℤ => CircleL2) 2 :=
  torusHilbertSum.linearIsometryEquiv

private def diagonalUnitary (t : ℝ) : lp (fun _ : ℤ => CircleL2) 2 ≃ₗᵢ[ℂ]
    lp (fun _ : ℤ => CircleL2) 2 := by
  let F (t : ℝ) (x : lp (fun _ : ℤ => CircleL2) 2) : lp (fun _ : ℤ => CircleL2) 2 :=
    ⟨fun m => circleUnitary (t*m) (x m), by
      apply Memℓp.of_norm
      simpa only [LinearIsometryEquiv.norm_map] using (lp.memℓp x).norm⟩
  refine {
    toFun := F t
    invFun := F (-t)
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_
    norm_map' := ?_ }
  · intro x y
    apply lp.ext
    funext m
    exact map_add (circleUnitary _) (x m) (y m)
  · intro c x
    apply lp.ext
    funext m
    exact map_smul (circleUnitary _) c (x m)
  · intro x
    apply lp.ext
    funext m
    change circleUnitary ((-t)*m) (circleUnitary (t*m) (x m)) = x m
    rw [← circleUnitary_add, neg_mul, neg_add_cancel, circleUnitary_zero]
  · intro x
    apply lp.ext
    funext m
    change circleUnitary (t*m) (circleUnitary ((-t)*m) (x m)) = x m
    rw [← circleUnitary_add, neg_mul, add_neg_cancel, circleUnitary_zero]
  · intro x
    have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    apply Real.rpow_left_injOn h.ne' (norm_nonneg _) (norm_nonneg _)
    change ‖F t x‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum h, lp.norm_rpow_eq_tsum h]
    change (∑' m : ℤ, ‖circleUnitary (t*m) (x m)‖ ^ (2 : ℝ≥0∞).toReal) = _
    simp only [LinearIsometryEquiv.norm_map]

private theorem diagonalUnitary_apply (t : ℝ) (x : lp (fun _ : ℤ => CircleL2) 2) (m : ℤ) :
    diagonalUnitary t x m = circleUnitary (t*m) (x m) := rfl

private def torusUnitary (t : ℝ) :
    Hilbert torusMeasure.{u} ≃ₗᵢ[ℂ] Hilbert torusMeasure.{u} :=
  (torusDecomp.trans (diagonalUnitary t)).trans torusDecomp.symm

private theorem torusUnitary_zero (x : Hilbert torusMeasure.{u}) : torusUnitary 0 x = x := by
  apply torusDecomp.injective
  simp only [torusUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  ext m
  rw [diagonalUnitary_apply, zero_mul, circleUnitary_zero]

private theorem torusUnitary_add (s t : ℝ) (x : Hilbert torusMeasure.{u}) :
    torusUnitary (s+t) x = torusUnitary s (torusUnitary t x) := by
  apply torusDecomp.injective
  simp only [torusUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  ext m
  rw [diagonalUnitary_apply, diagonalUnitary_apply, diagonalUnitary_apply, add_mul,
    circleUnitary_add]

private theorem torusDecomp_mode (m : ℤ) (f : CircleL2) :
    torusDecomp.{u} (modeEmbedding m f) = lp.single 2 m f := by
  apply torusDecomp.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (torusHilbertSum.linearIsometryEquiv_symm_apply_single f).symm

private theorem torusUnitary_mode (t : ℝ) (m : ℤ) (f : C(TorusCircle, ℂ)) :
    torusUnitary.{u} t (modeProductL2 m f) =
      modeProductL2 m (weightedCircleFlow (t*m) f) := by
  rw [← modeEmbedding_toL2, ← modeEmbedding_toL2, ← circleUnitary_toL2]
  apply torusDecomp.injective
  simp only [torusUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    torusDecomp_mode]
  ext n
  by_cases h : n = m
  · subst n
    rw [diagonalUnitary_apply, lp.single_apply_self, lp.single_apply_self]
  · rw [diagonalUnitary_apply, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

end TorusUnitary

section TorusStrongContinuity

private theorem weight_joint_continuous : Continuous (fun p : ℝ × TorusCircle => weight p.1 p.2) := by
  have hA : Continuous (fun p : ℝ × TorusCircle => mobiusA p.1) :=
    Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_fst.div_const _))
  have hB : Continuous (fun p : ℝ × TorusCircle => mobiusB p.1) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (continuous_fst.div_const _))).neg
  exact ((hB.mul ((fourier 1).continuous.comp continuous_snd)).add hA).norm.inv₀
    (fun p => norm_ne_zero_iff.mpr (mobius_den_ne p.1 (Circle.norm_coe _)))

private theorem weightedCircleFlow_continuous (f : C(TorusCircle, ℂ)) :
    Continuous (fun s : ℝ => weightedCircleFlow s f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (Complex.continuous_ofReal.comp weight_joint_continuous).mul
    (f.continuous.comp circleFlow_continuous)

private theorem torusUnitary_mode_continuous (m : ℤ) (f : C(TorusCircle, ℂ)) :
    Continuous (fun t => torusUnitary.{u} t (modeProductL2 m f)) := by
  simp_rw [torusUnitary_mode, ← modeEmbedding_toL2]
  exact (modeEmbedding.{u} m).continuous.comp
    ((ContinuousMap.toLp 2 circleMeasure ℂ).continuous.comp
      ((weightedCircleFlow_continuous f).comp (continuous_id.mul_const (m : ℝ))))

private theorem torusUnitary_continuous (f : Hilbert torusMeasure.{u}) :
    Continuous (fun t => torusUnitary.{u} t f) := by
  let V := Submodule.span ℂ (range torusModeL2.{u})
  have hc (x : Hilbert torusMeasure.{u}) (hx : x ∈ V) :
      Continuous (fun t => torusUnitary.{u} t x) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩
      rw [← modeProduct_fourier]
      exact torusUnitary_mode_continuous m.2 (fourier m.1)
    · simpa only [map_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : Hilbert torusMeasure.{u})))
    · intro x y _ _ hx hy
      simpa only [map_add, Pi.add_def] using hx.add hy
    · intro c x _ hx
      simpa only [map_smul, Pi.smul_def] using hx.const_smul c
  have hd : f ∈ closure (V : Set (Hilbert torusMeasure.{u})) := by
    change f ∈ V.topologicalClosure
    exact torusModeL2_span_dense.{u} ▸ Submodule.mem_top
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hc g hg).continuousAt
    (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hmid := hnear hs
  have h₁ := dist_triangle (torusUnitary s f) (torusUnitary s g) (torusUnitary t f)
  have h₂ := dist_triangle (torusUnitary s g) (torusUnitary t g) (torusUnitary t f)
  rw [(torusUnitary s).isometry.dist_eq] at h₁
  rw [(torusUnitary t).isometry.dist_eq, dist_comm g f] at h₂
  linarith

end TorusStrongContinuity


section TorusCoordinateDerivatives

private def torusLift (f : Torus.{u} → ℂ) (p : ℝ × ℝ) : ℂ :=
  f (ULift.up (p.1 : TorusCircle), (p.2 : TorusCircle))

private theorem torusLift_smooth (f : SmoothFunction 2 Torus.{u}) :
    ContDiff ℝ ∞ (torusLift.{u} f) := by
  have h := (torus_smooth_lift f).comp torusCoords.contDiff
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (ULift.up (p.1 : TorusCircle), (p.2 : TorusCircle)))
  simpa only [Function.comp_def, torusQuotient, ContinuousLinearEquiv.symm_apply_apply] using h

private def dx (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ f p (1,0)
private def dy (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ f p (0,1)

private theorem dx_smooth {f : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dx f) :=
  (h.fderiv_right (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by rw [ENat.coe_top_add_one])).clm_apply contDiff_const

private theorem dy_smooth {f : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dy f) :=
  (h.fderiv_right (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by rw [ENat.coe_top_add_one])).clm_apply contDiff_const

private theorem dx_hasDerivAt {f : ℝ × ℝ → ℂ} (h : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun a : ℝ => f (a,y)) (dx f (x,y)) x := by
  exact (h (x,y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem dy_hasDerivAt {f : ℝ × ℝ → ℂ} (h : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun b : ℝ => f (x,b)) (dy f (x,y)) y := by
  exact (h (x,y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private theorem dx_dy_comm {f : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    dy (dx f) p = dx (dy f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (h.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt.differentiableAt one_ne_zero
  have he (v : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ f q v) p =
      (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) p) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (0,1) =
    fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (1,0)
  rw [he, he]
  exact (h.contDiffAt (x := p)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      (0,1) (1,0)

private def xSpeed (x : ℝ) : ℝ := (fourier 1 (x : TorusCircle)).im / (2 * Real.pi)
private def xWeight (x : ℝ) : ℝ := (fourier 1 (x : TorusCircle)).re / 2

private theorem xSpeed_hasDerivAt (x : ℝ) : HasDerivAt xSpeed (2 * xWeight x) x := by
  have h₀ : HasDerivAt (fun y : ℝ => fourier 1 (y : TorusCircle))
      ((2 * Real.pi * Complex.I) * fourier 1 (x : TorusCircle)) x := by
    simpa only [Int.cast_one, mul_one, Complex.ofReal_one, div_one] using hasDerivAt_fourier 1 1 x
  have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h₀).div_const (2 * Real.pi)
  change HasDerivAt xSpeed
    (Complex.imCLM ((2 * Real.pi * Complex.I) * fourier 1 (x : TorusCircle)) / _) x at h
  convert h using 1
  simp only [xWeight, Complex.imCLM_apply, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, zero_add, add_zero,
    Complex.ofReal_im, Complex.ofReal_re]
  norm_num
  field_simp [Real.pi_ne_zero]

private theorem torusCoords_basis_zero :
    torusCoords (1,0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  rw [EuclideanSpace.basisFun_apply]
  ext j
  change _ = (PiLp.single (β := fun _ : Fin 2 => ℝ) 2 0 1).ofLp j
  rw [PiLp.ofLp_single]
  fin_cases j <;> simp [torusCoords, Pi.single_apply]

private theorem torusCoords_basis_one :
    torusCoords (0,1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [EuclideanSpace.basisFun_apply]
  ext j
  change _ = (PiLp.single (β := fun _ : Fin 2 => ℝ) 2 1 1).ofLp j
  rw [PiLp.ofLp_single]
  fin_cases j <;> simp [torusCoords, Pi.single_apply]

private theorem transportLift_eq (f : SmoothFunction 2 Torus.{u}) (z : Coordinates 2) :
    transportLift f z =
      -((fourier 1 (torusQuotient.{u} z).1.down).re : ℝ) / (4 * Real.pi) *
        fderiv ℝ (fun w => f (torusQuotient w)) z (EuclideanSpace.basisFun (Fin 2) ℝ 1)
      + (-((fourier 1 (torusQuotient.{u} z).1.down).im : ℝ) / (4 * Real.pi ^ 2)) *
        fderiv ℝ (fderiv ℝ (fun w => f (torusQuotient w))) z
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  classical
  rw [transportLift, Fin.sum_univ_three]
  have h0 : (∑ indices : Fin 0 → Fin 2, transportCoefficient 0 indices (torusQuotient.{u} z) *
      iteratedFDeriv ℝ 0 (fun w => f (torusQuotient w)) z
        (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (indices i))) = 0 := by
    simp [transportCoefficient]
  erw [h0, zero_add]
  congr 1
  · change (∑ indices : Fin 1 → Fin 2, transportCoefficient (1 : Fin 3) indices (torusQuotient.{u} z) *
        iteratedFDeriv ℝ 1 (fun w => f (torusQuotient w)) z
          (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (indices i))) = _
    rw [Finset.sum_eq_single (fun _ : Fin 1 => (1 : Fin 2))]
    · simp [transportCoefficient]
    · intro a _ ha
      have ha' : ¬∀ i, a i = 1 := fun h => ha (funext h)
      simp [transportCoefficient, ha']
    · simp
  · change (∑ indices : Fin 2 → Fin 2, transportCoefficient (2 : Fin 3) indices (torusQuotient.{u} z) *
        iteratedFDeriv ℝ 2 (fun w => f (torusQuotient w)) z
          (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (indices i))) = _
    rw [Finset.sum_eq_single (fun i : Fin 2 => i)]
    · simp [transportCoefficient, iteratedFDeriv_two_apply]
    · intro a _ ha
      have ha' : ¬∀ i, (a i).val = i.val := fun h => ha (funext fun i => Fin.ext (h i))
      simp [transportCoefficient, ha']
    · simp

private theorem transportDifferential_lift (f : SmoothFunction 2 Torus.{u}) (p : ℝ × ℝ) :
    torusLift (transportDifferential f) p =
      -((xWeight p.1 : ℝ) * dy (torusLift f) p
        + (xSpeed p.1 : ℝ) * dx (dy (torusLift f)) p) / (2 * Real.pi) := by
  let F := fun z => f (torusQuotient z)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hF : ContDiff ℝ ∞ F := torus_smooth_lift f
  have he (q : ℝ × ℝ) : dy (torusLift f) q = fderiv ℝ F (torusCoords q) e := by
    change fderiv ℝ (F ∘ torusCoords) q (0,1) = _
    rw [fderiv_comp q (hF.contDiffAt.differentiableAt (by simp)) torusCoords.differentiableAt]
    rw [torusCoords.hasFDerivAt.fderiv]
    exact congrArg _ torusCoords_basis_one
  have hef (q : Coordinates 2) :
      HasFDerivAt (fun z => fderiv ℝ F z e)
        ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ F) q)) q := by
    exact (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp q
      ((hF.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have hxy : dx (dy (torusLift f)) p =
      fderiv ℝ (fderiv ℝ F) (torusCoords p) (EuclideanSpace.basisFun (Fin 2) ℝ 0) e := by
    rw [dx, funext he]
    change fderiv ℝ ((fun z => fderiv ℝ F z e) ∘ torusCoords) p (1,0) = _
    rw [((hef (torusCoords p)).comp p torusCoords.hasFDerivAt).fderiv]
    simp [torusCoords_basis_zero]
  have hp : torusQuotient.{u} (torusCoords p) = (ULift.up (p.1 : TorusCircle), (p.2 : TorusCircle)) := by
    simp [torusQuotient]
  change transportLift f (torusRepresentative (ULift.up (p.1 : TorusCircle), (p.2 : TorusCircle))) = _
  rw [← hp, transportLift_periodic f (torusRepresentative_spec _), transportLift_eq, he, hxy, hp]
  unfold xWeight xSpeed
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

end TorusCoordinateDerivatives

section CircleVelocity

private def circleAngle (z : ℂ) : ℝ := (Complex.log z).im / (2 * Real.pi)

private theorem circleAngle_coe (z : TorusCircle) :
    (circleAngle (fourier 1 z) : TorusCircle) = z := by
  apply torusCircleHomeo.injective
  apply Subtype.ext
  rw [torusCircleHomeo_coe, fourier_coe_apply]
  have he := congrArg (fun y : Circle => (y : ℂ)) (Circle.exp_arg (torusCircleHomeo z))
  rw [Circle.coe_exp] at he
  rw [← he]
  congr 1
  simp only [circleAngle, Complex.log_im, ← torusCircleHomeo_coe,
    Int.cast_one, mul_one, div_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [Real.pi_ne_zero]

private def relativeLift (a s x : ℝ) : ℝ :=
  a + circleAngle (complexFlow s (fourier 1 (x : TorusCircle)) *
    conj (fourier 1 (a : TorusCircle)))

private theorem relativeLift_coe (a s x : ℝ) :
    (relativeLift a s x : TorusCircle) = circleFlow s (x : TorusCircle) := by
  have h : complexFlow s (fourier 1 (x : TorusCircle)) * conj (fourier 1 (a : TorusCircle)) =
      fourier 1 (circleFlow s (x : TorusCircle) - (a : TorusCircle)) := by
    rw [← circleFlow_coe, torusCircleHomeo_coe]
    simp only [fourier_one, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
      Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [relativeLift, h, AddCircle.coe_add, circleAngle_coe, add_comm, sub_add_cancel]

private theorem mobiusA_time_deriv : HasDerivAt mobiusA 0 0 := by
  have h0 := (hasDerivAt_id (0 : ℝ)).div_const 2
  have h := (Real.hasDerivAt_cosh ((0 : ℝ) / 2)).comp (0 : ℝ) h0
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun s : ℝ => ((Real.cosh (s / 2) : ℝ) : ℂ)) _ 0 at hc
  change HasDerivAt (fun s : ℝ => ((Real.cosh (s / 2) : ℝ) : ℂ)) 0 0
  simpa only [zero_div, Real.sinh_zero, zero_mul,
    Complex.ofRealCLM_apply, Complex.ofReal_zero] using hc

private theorem mobiusB_time_deriv : HasDerivAt mobiusB (-(1/2 : ℂ)) 0 := by
  have h0 := (hasDerivAt_id (0 : ℝ)).div_const 2
  have h := (Real.hasDerivAt_sinh ((0 : ℝ) / 2)).comp (0 : ℝ) h0
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h).neg
  change HasDerivAt (fun s : ℝ => -((Real.sinh (s / 2) : ℝ) : ℂ)) _ 0 at hc
  change HasDerivAt (fun s : ℝ => -((Real.sinh (s / 2) : ℝ) : ℂ)) _ 0
  simpa only [zero_div, Real.cosh_zero, one_mul,
    Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hc

private theorem den_time_deriv (z : ℂ) :
    HasDerivAt (fun s => mobiusDen s z) (-z/2) 0 := by
  have h := (mobiusB_time_deriv.mul_const z).add mobiusA_time_deriv
  have he : -(1 / 2 : ℂ) * z + 0 = -z/2 := by ring
  change HasDerivAt (fun s => mobiusDen s z) _ 0 at h
  rwa [he] at h

private theorem flow_time_deriv (z : ℂ) :
    HasDerivAt (fun s => complexFlow s z) ((z^2 - 1)/2) 0 := by
  have hd : mobiusDen 0 z = 1 := by norm_num [mobiusDen, mobiusA, mobiusB]
  have hn : mobiusNum 0 z = z := by norm_num [mobiusNum, mobiusA, mobiusB]
  have h := ((mobiusA_time_deriv.mul_const z).add mobiusB_time_deriv).div
    (den_time_deriv z) (hd ▸ one_ne_zero)
  change HasDerivAt (fun s => complexFlow s z)
    (((0 * z + -(1/2)) * mobiusDen 0 z - mobiusNum 0 z * (-z/2)) / (mobiusDen 0 z)^2) 0 at h
  rw [hd, hn] at h
  convert h using 1
  ring

private theorem circle_conj_mul (x : TorusCircle) :
    fourier 1 x * conj (fourier 1 x) = 1 := by
  rw [← torusCircleHomeo_coe, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private theorem flow_time_zero (z : ℂ) : complexFlow 0 z = z := by
  norm_num [complexFlow, mobiusDen, mobiusNum, mobiusA, mobiusB]

private theorem relativeLift_time_deriv (x : ℝ) :
    HasDerivAt (fun s => relativeLift x s x) (xSpeed x) 0 := by
  let z := fourier 1 (x : TorusCircle)
  have hz : z * conj z = 1 := circle_conj_mul _
  have hs : complexFlow 0 z * conj z ∈ Complex.slitPlane := by
    rw [flow_time_zero, hz]
    exact Complex.one_mem_slitPlane
  have hc := ((flow_time_deriv z).mul_const (conj z)).clog_real hs
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc).div_const (2 * Real.pi)
  have h := hi.const_add x
  have he : (z ^ 2 - 1) / 2 * conj z = (z - conj z) / 2 := by
    linear_combination z / 2 * hz
  change HasDerivAt (fun s => relativeLift x s x)
    (Complex.imCLM (((z ^ 2 - 1) / 2 * conj z) / (complexFlow 0 z * conj z)) /
      (2 * Real.pi)) 0 at h
  rw [he, flow_time_zero, hz, div_one] at h
  convert h using 1
  simp [xSpeed, z]

private theorem relativeLift_time_zero (x : ℝ) : relativeLift x 0 x = x := by
  rw [relativeLift, flow_time_zero, circle_conj_mul]
  simp [circleAngle]

private theorem weight_time_deriv (x : ℝ) :
    HasDerivAt (fun s => weight s (x : TorusCircle)) (xWeight x) 0 := by
  let z := fourier 1 (x : TorusCircle)
  have h₀ : mobiusDen 0 z = 1 := by norm_num [mobiusDen, mobiusA, mobiusB]
  have hc := (den_time_deriv z).inner ℂ (den_time_deriv z)
  have hi := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have hsq : HasDerivAt (fun s => ‖mobiusDen s z‖ ^ 2) (-z.re) 0 := by
    change HasDerivAt (fun s => (inner ℂ (mobiusDen s z) (mobiusDen s z)).re)
      (inner ℂ (mobiusDen 0 z) (-z/2) + inner ℂ (-z/2) (mobiusDen 0 z)).re 0 at hi
    rw [h₀] at hi
    convert hi using 1
    · exact funext fun s => (inner_self_eq_norm_sq (𝕜 := ℂ) (mobiusDen s z)).symm
    · simp [RCLike.inner_apply, Complex.div_re]
      ring
  have hpos : ‖mobiusDen 0 z‖ ^ 2 ≠ 0 := by simp [h₀]
  have hs := hsq.sqrt hpos
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hi := hs.inv (show ‖mobiusDen 0 z‖ ≠ 0 by simp [h₀])
  change HasDerivAt (fun s => weight s (x : TorusCircle)) _ 0 at hi
  rw [h₀] at hi
  simpa [xWeight, z, neg_div] using hi

end CircleVelocity

section CircleCore

private theorem fourier_real_smooth (m : ℤ) :
    ContDiff ℝ ∞ (fun x : ℝ => fourier m (x : TorusCircle)) := by
  simp_rw [fourier_coe_apply]
  exact (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ |>.comp
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const (1 : ℂ)) :
      ContDiff ℝ ∞ (fun x : ℝ => (2 * Real.pi * Complex.I * m : ℂ) * x / 1))

private theorem complexFlow_spatial_smooth (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ContDiffAt ℂ ∞ (complexFlow s) z :=
  ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) (mobius_den_ne s hz)

private theorem relativeLift_spatial_smooth (s x a : ℝ)
    (ha : (a : TorusCircle) = circleFlow s (x : TorusCircle)) :
    ContDiffAt ℝ ∞ (relativeLift a s) x := by
  have hs : complexFlow s (fourier 1 (x : TorusCircle)) *
      conj (fourier 1 (a : TorusCircle)) ∈ Complex.slitPlane := by
    rw [← circleFlow_coe, torusCircleHomeo_coe, ← ha, circle_conj_mul]
    exact Complex.one_mem_slitPlane
  have h₁ :=
    ((complexFlow_spatial_smooth s (Circle.norm_coe (torusCircleHomeo (x : TorusCircle)) :
        ‖(torusCircleHomeo (x : TorusCircle) : ℂ)‖ = 1)))
  rw [torusCircleHomeo_coe] at h₁
  have hf := ((h₁.restrict_scalars ℝ).comp x (fourier_real_smooth 1).contDiffAt).mul
    (contDiffAt_const (c := conj (fourier 1 (a : TorusCircle))))
  have hl := ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp x hf
  exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp x hl).div_const _)

private theorem weight_real_smooth (s : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => weight s (x : TorusCircle)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ => mobiusDen s (fourier 1 (y : TorusCircle))) x :=
    (contDiffAt_const.mul (fourier_real_smooth 1).contDiffAt).add contDiffAt_const
  have hn : mobiusDen s (fourier 1 (x : TorusCircle)) ≠ 0 := mobius_den_ne s (Circle.norm_coe _)
  exact (hd.norm ℂ hn).inv (norm_ne_zero_iff.mpr hn)

private def CircleSmooth (f : C(TorusCircle, ℂ)) : Prop :=
  ContDiff ℝ ∞ (fun x : ℝ => f (x : TorusCircle))

private theorem weightedCircleFlow_smooth (s : ℝ) {f : C(TorusCircle, ℂ)} (hf : CircleSmooth f) :
    CircleSmooth (weightedCircleFlow s f) := by
  rw [CircleSmooth, contDiff_iff_contDiffAt]
  intro x
  let a := circleAngle (fourier 1 (circleFlow s (x : TorusCircle)))
  have ha : (a : TorusCircle) = circleFlow s (x : TorusCircle) := circleAngle_coe _
  have h := (weight_real_smooth s).contDiffAt (x := x)
  have h' := hf.contDiffAt.comp x (relativeLift_spatial_smooth s x a ha)
  have hm := (Complex.ofRealCLM.contDiff.contDiffAt.comp x h).mul h'
  change ContDiffAt ℝ ∞ (fun y : ℝ => (weight s (y : TorusCircle) : ℂ) * f (relativeLift a s y : TorusCircle)) x at hm
  simp_rw [relativeLift_coe] at hm
  exact hm

private theorem circle_deriv_periodic (f : C(TorusCircle, ℂ)) :
    Function.Periodic (deriv (fun x : ℝ => f (x : TorusCircle))) 1 := by
  intro x
  rw [← deriv_comp_add_const]
  simp only [AddCircle.coe_add_period]

private def circleDeriv (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) : C(TorusCircle, ℂ) where
  toFun := (circle_deriv_periodic f).lift
  continuous_toFun := by
    apply (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).isQuotientMap.continuous_iff.mpr
    have h : ContDiff ℝ ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) (fun x : ℝ => f (x : TorusCircle)) := by
      rw [ENat.coe_top_add_one]
      exact hf
    exact h.deriv'.continuous

private def circleGenerator (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) : C(TorusCircle, ℂ) :=
  ⟨fun x => ((fourier 1 x).re / 2 : ℝ) * f x
       + ((fourier 1 x).im / (2 * Real.pi) : ℝ) * circleDeriv f hf x,
    ((Complex.continuous_ofReal.comp
      ((Complex.continuous_re.comp (fourier 1).continuous).div_const _)).mul f.continuous).add
      ((Complex.continuous_ofReal.comp
        ((Complex.continuous_im.comp (fourier 1).continuous).div_const _)).mul (circleDeriv f hf).continuous)⟩

private theorem circleGenerator_eval (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) (x : ℝ) :
    circleGenerator f hf (x : TorusCircle) =
      (xWeight x : ℝ) * f (x : TorusCircle) +
      (xSpeed x : ℝ) * deriv (fun y : ℝ => f (y : TorusCircle)) x := rfl

private theorem weightedCircleFlow_time_deriv_zero (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f)
    (x : TorusCircle) :
    HasDerivAt (fun s => weightedCircleFlow s f x) (circleGenerator f hf x) 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    have hx : HasDerivAt (fun y : ℝ => f (y : TorusCircle))
        (deriv (fun y : ℝ => f (y : TorusCircle)) x) (relativeLift x 0 x) := by
      rw [relativeLift_time_zero]
      exact (hf.differentiable (by simp) x).hasDerivAt
    have hw := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (weight_time_deriv x)
    have hx' := hx.scomp (0 : ℝ) (relativeLift_time_deriv x)
    have h := hw.mul hx'
    change HasDerivAt (fun s => (weight s (x : TorusCircle) : ℂ) * f (relativeLift x s x : TorusCircle)) _ 0 at h
    simpa only [weightedCircleFlow, ContinuousMap.coe_mk, Function.comp_def, relativeLift_coe,
      circleFlow_zero, weight_zero, Complex.ofReal_one, one_mul, Complex.real_smul, mul_comm,
      add_comm, circleGenerator_eval, Complex.ofRealCLM_apply] using h

private theorem weightedCircleFlow_time_deriv (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f)
    (t : ℝ) : HasDerivAt (fun s => weightedCircleFlow s f)
      (weightedCircleFlow t (circleGenerator f hf)) t := by
  let g := fun s => weightedCircleFlow s (circleGenerator f hf)
  have cg : Continuous g := weightedCircleFlow_continuous _
  have hp (s : ℝ) (x : TorusCircle) :
      HasDerivAt (fun r => weightedCircleFlow r f x) (g s x) s := by
    have h0 := (weightedCircleFlow_time_deriv_zero f hf (circleFlow s x)).const_mul
      (↑(weight s x) : ℂ)
    have h : HasDerivAt (fun r => weightedCircleFlow (s+r) f x) (g s x) (s-s) := by
      rw [sub_self]
      simp_rw [weightedCircleFlow_add]
      exact h0
    simpa only [add_comm s, sub_add_cancel] using h.comp_sub_const s s
  have he (s : ℝ) : (∫ r in 0..s, g r) + weightedCircleFlow 0 f = weightedCircleFlow s f := by
    ext x
    have hc := (ContinuousMap.evalCLM ℝ x).continuous.comp cg
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hp r x)
      (hc.intervalIntegrable 0 s)
    have hlin := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      (cg.intervalIntegrable (μ := volume) 0 s)
    change (∫ r in 0..s, g r x) = (∫ r in 0..s, g r) x at hlin
    change (∫ r in 0..s, g r) x + weightedCircleFlow 0 f x = weightedCircleFlow s f x
    rw [← hlin, hh, sub_add_cancel]
  have h := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable (μ := volume) 0 t)
    cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  simpa only [he] using h.add_const (weightedCircleFlow 0 f)

end CircleCore


section TorusCore

private def smoothModeProduct (m : ℤ) (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) :
    SmoothFunction 2 Torus.{u} :=
  ⟨modeProduct m f, smooth_of_torus_lift
    (((hf.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff).mul
      ((fourier_real_smooth m).comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)).comp torusCoords.symm.contDiff)⟩

private theorem smoothModeProduct_l2 (m : ℤ) (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) :
    smoothToL2 torusMeasure.{u} (smoothModeProduct m f hf) = modeProductL2.{u} m f := rfl

private theorem transportDifferential_mode (m : ℤ) (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) :
    smoothToL2 torusMeasure.{u} (transportDifferential (smoothModeProduct m f hf)) =
      (-Complex.I * m) • modeProductL2.{u} m (circleGenerator f hf) := by
  have hfor (y : ℝ) : HasDerivAt (fun b : ℝ => fourier m (b : TorusCircle))
      ((2 * Real.pi * Complex.I * m) * fourier m (y : TorusCircle)) y := by
    simpa only [Complex.ofReal_one, div_one] using hasDerivAt_fourier 1 m y
  let F := torusLift.{u} (smoothModeProduct m f hf)
  have hF : ContDiff ℝ ∞ F := torusLift_smooth _
  have hy (p : ℝ × ℝ) : dy F p =
      f (p.1 : TorusCircle) * ((2 * Real.pi * Complex.I * m) * fourier m (p.2 : TorusCircle)) := by
    have h := (hfor p.2).const_mul (f (p.1 : TorusCircle))
    change HasDerivAt (fun b => F (p.1,b)) _ p.2 at h
    exact (dy_hasDerivAt (hF.differentiable (by simp)) p.1 p.2).unique h
  have hxy (p : ℝ × ℝ) : dx (dy F) p =
      deriv (fun x : ℝ => f (x : TorusCircle)) p.1 *
        ((2 * Real.pi * Complex.I * m) * fourier m (p.2 : TorusCircle)) := by
    have h := dx_hasDerivAt ((dy_smooth hF).differentiable (by simp)) p.1 p.2
    simp_rw [hy] at h
    exact h.unique (((hf.differentiable (by simp) p.1).hasDerivAt).mul_const _)
  change ContinuousMap.toLp 2 torusMeasure.{u} ℂ
    ⟨transportDifferential (smoothModeProduct m f hf), _⟩ =
    (-Complex.I * m) • ContinuousMap.toLp 2 torusMeasure.{u} ℂ (modeProduct m (circleGenerator f hf))
  rw [← map_smul]
  congr 1
  ext p
  rcases p with ⟨⟨x⟩,y⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      change torusLift (transportDifferential (smoothModeProduct m f hf)) (x,y) =
        (-Complex.I * m) * (circleGenerator f hf (x : TorusCircle) * fourier m (y : TorusCircle))
      rw [transportDifferential_lift, show torusLift (smoothModeProduct m f hf) = F from rfl,
        hy, hxy, circleGenerator_eval]
      field_simp [Real.pi_ne_zero]

private theorem mode_hasDerivAt_zero (m : ℤ) (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f) :
    HasDerivAt (fun t => torusUnitary.{u} t (smoothToL2 torusMeasure.{u} (smoothModeProduct m f hf)))
      (Complex.I • smoothToL2 torusMeasure.{u} (transportDifferential (smoothModeProduct m f hf))) 0 := by
  let g := circleGenerator f hf
  let B : C(TorusCircle, ℂ) →L[ℝ] Hilbert torusMeasure.{u} :=
    ((modeEmbeddingCLM m).comp (ContinuousMap.toLp 2 circleMeasure ℂ)).restrictScalars ℝ
  have ht := (hasDerivAt_id (0 : ℝ)).mul_const (m : ℝ)
  have hW := (weightedCircleFlow_time_deriv f hf ((0 : ℝ) * m)).scomp (0 : ℝ) ht
  have h := B.hasFDerivAt.comp_hasDerivAt 0 hW
  have hB (f' : C(TorusCircle, ℂ)) : B f' = modeProductL2 m f' := modeEmbeddingCLM_toL2 m f'
  have hscalar : (m : ℝ) • g = (m : ℂ) • g := by
    ext x
    simp [Complex.real_smul]
  change HasDerivAt (fun t => B (weightedCircleFlow (t*m) f))
    (B ((1 * (m : ℝ)) • (weightedCircleFlow (0*m) g))) 0 at h
  simp only [hB, zero_mul, one_mul, weightedCircleFlow_zero, hscalar, map_smul] at h
  rw [smoothModeProduct_l2, transportDifferential_mode, smul_smul]
  simp_rw [torusUnitary_mode]
  convert h using 1
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private def corePairs : Set (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}) :=
  {p | ∃ (m : ℤ) (f : C(TorusCircle, ℂ)) (hf : CircleSmooth f),
    p = (smoothToL2 torusMeasure.{u} (smoothModeProduct m f hf),
      smoothToL2 torusMeasure.{u} (transportDifferential (smoothModeProduct m f hf)))}

private def torusCore : Submodule ℂ (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}) :=
  Submodule.span ℂ (corePairs.{u})

private theorem torusCore_dense : Dense (Prod.fst '' (torusCore.{u} : Set (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}))) := by
  let F : (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}) →ₗ[ℂ] Hilbert torusMeasure.{u} :=
    LinearMap.fst ℂ _ _
  change Dense (SetLike.coe (torusCore.{u}.map F) : Set (Hilbert torusMeasure.{u}))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← torusModeL2_span_dense.{u}]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro _ ⟨⟨a,m⟩, rfl⟩
  have hf : CircleSmooth (fourier a) := fourier_real_smooth a
  refine ⟨_, Submodule.subset_span ⟨m, fourier a, hf, rfl⟩, ?_⟩
  exact (smoothModeProduct_l2 m (fourier a) hf).trans (modeProduct_fourier (a,m))

private theorem torusCore_deriv (x y : Hilbert torusMeasure.{u}) (h : (x,y) ∈ torusCore.{u}) :
    HasDerivAt (fun t => torusUnitary t x) (Complex.I • y) 0 := by
  change (fun (p : Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}) =>
    HasDerivAt (fun t => torusUnitary t p.1) (Complex.I • p.2) 0) (x,y)
  generalize (x,y) = p at h ⊢
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m,f,hf,rfl⟩ := hp
    exact mode_hasDerivAt_zero m f hf
  | zero =>
    change HasDerivAt (fun t => torusUnitary t (0 : Hilbert torusMeasure.{u}))
      (Complex.I • (0 : Hilbert torusMeasure.{u})) 0
    simp only [map_zero, smul_zero]
    exact hasDerivAt_const _ _
  | add a b _ _ ha hb =>
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
    exact ha.add hb
  | smul c a _ ha =>
    change HasDerivAt (fun t => torusUnitary t (c • a.1)) (Complex.I • c • a.2) 0
    simp only [map_smul, smul_comm Complex.I c]
    exact ha.const_smul c

private theorem torusCore_invariant (t : ℝ) (x y : Hilbert torusMeasure.{u})
    (h : (x,y) ∈ torusCore.{u}) : (torusUnitary t x, torusUnitary t y) ∈ torusCore.{u} := by
  change (fun p : Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u} =>
    (torusUnitary t p.1, torusUnitary t p.2) ∈ torusCore.{u}) (x,y)
  generalize (x,y) = p at h ⊢
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m,f,hf,rfl⟩ := hp
    let f' := weightedCircleFlow (t*m) f
    have hf' := weightedCircleFlow_smooth (t*m) hf
    have h₁ : torusUnitary t (smoothToL2 torusMeasure.{u} (smoothModeProduct m f hf)) =
        smoothToL2 torusMeasure.{u} (smoothModeProduct m f' hf') := by
      rw [smoothModeProduct_l2, torusUnitary_mode, smoothModeProduct_l2]
    have hd := mode_hasDerivAt_zero.{u} m f hf
    let B := (torusUnitary.{u} t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hg := B.hasFDerivAt.comp_hasDerivAt 0 hd
    have he (r : ℝ) : B (torusUnitary r (smoothToL2 torusMeasure.{u} (smoothModeProduct m f hf))) =
        torusUnitary r (smoothToL2 torusMeasure.{u} (smoothModeProduct m f' hf')) := by
      change torusUnitary t (torusUnitary r _) = _
      rw [← torusUnitary_add, add_comm, torusUnitary_add, h₁]
    change HasDerivAt (fun r => B (torusUnitary r _)) (torusUnitary t (Complex.I • _)) 0 at hg
    simp_rw [he, map_smul] at hg
    have h₂ := (smul_right_injective (Hilbert torusMeasure.{u}) Complex.I_ne_zero)
      (hg.unique (mode_hasDerivAt_zero m f' hf'))
    exact Submodule.subset_span ⟨m,f',hf',Prod.ext h₁ h₂⟩
  | zero =>
    change (torusUnitary t 0, torusUnitary t 0) ∈ torusCore.{u}
    simp only [map_zero]
    exact torusCore.{u}.zero_mem
  | add a b _ _ ha hb =>
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact torusCore.{u}.add_mem ha hb
  | smul c a _ ha =>
    change (torusUnitary t (c • a.1), torusUnitary t (c • a.2)) ∈ torusCore.{u}
    simp only [map_smul]
    exact torusCore.{u}.smul_mem c ha

private theorem torusUnitary_evolvedMode (t : ℝ) (m : ℤ) :
    torusUnitary t (modeL2.{u} m) = ContinuousMap.toLp 2 torusMeasure.{u} ℂ (evolvedMode t m) := by
  have h : modeL2.{u} m = modeProductL2.{u} m 1 := by
    change ContinuousMap.toLp 2 torusMeasure.{u} ℂ _ = ContinuousMap.toLp 2 torusMeasure.{u} ℂ _
    congr 1
    ext p
    simp [mode, modeProduct]
  rw [h, torusUnitary_mode]
  change ContinuousMap.toLp 2 torusMeasure.{u} ℂ (modeProduct m _) = _
  congr 1
  ext p
  simp [modeProduct, weightedCircleFlow, evolvedMode, mode]

end TorusCore

section TransportSymmetry

private abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
private abbrev unitSquareMeasure : Measure (ℝ × ℝ) := unitIntervalMeasure.prod unitIntervalMeasure

private def torusFromPair (p : ℝ × ℝ) : Torus.{u} :=
  (ULift.up (p.1 : TorusCircle), (p.2 : TorusCircle))

private theorem torusFromPair_measure :
    MeasurePreserving torusFromPair.{u} unitSquareMeasure torusMeasure.{u} := by
  have h : MeasurePreserving (ULift.up : TorusCircle → ULift.{u} TorusCircle)
      AddCircle.haarAddCircle (AddCircle.haarAddCircle.map ULift.up) :=
    ⟨measurable_up, rfl⟩
  have h' : MeasurePreserving ((↑) : ℝ → TorusCircle) unitIntervalMeasure AddCircle.haarAddCircle := by
    simpa only [zero_add] using circle_quotient_measure 0
  exact (h.comp h').prod h'

private theorem unitSquare_integrable {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Integrable f unitSquareMeasure := by
  rw [unitSquareMeasure, unitIntervalMeasure, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem unitInterval_integral_eq_zero {f g : ℝ → ℂ}
    (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) (hper : f 1 = f 0) :
    ∫ x, g x ∂unitIntervalMeasure = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun x _ => hd x) (hg.intervalIntegrable 0 1)
  rw [hper, sub_self, intervalIntegral.integral_of_le zero_le_one] at h
  simpa only [unitIntervalMeasure, restrict_Ioo_eq_restrict_Ioc] using h

private theorem unitSquare_dx_integral_eq_zero {f g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hd : ∀ x y, HasDerivAt (fun r => f (r,y)) (g (x,y)) x)
    (hper : ∀ y, f (1,y) = f (0,y)) : ∫ p, g p ∂unitSquareMeasure = 0 := by
  rw [unitSquareMeasure, integral_prod_symm g (unitSquare_integrable hg)]
  have hz (y : ℝ) : (∫ x, g (x,y) ∂unitIntervalMeasure) = 0 :=
    unitInterval_integral_eq_zero (hg.comp (continuous_id.prodMk continuous_const))
      (fun x => hd x y) (hper y)
  simp_rw [hz, integral_zero]

private theorem unitSquare_dy_integral_eq_zero {f g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y)
    (hper : ∀ x, f (x,1) = f (x,0)) : ∫ p, g p ∂unitSquareMeasure = 0 := by
  rw [unitSquareMeasure, integral_prod g (unitSquare_integrable hg)]
  have hz (x : ℝ) : (∫ y, g (x,y) ∂unitIntervalMeasure) = 0 :=
    unitInterval_integral_eq_zero (hg.comp (continuous_const.prodMk continuous_id))
      (hd x) (hper x)
  simp_rw [hz, integral_zero]

private theorem circle_one_eq_zero : ((1 : ℝ) : TorusCircle) = ((0 : ℝ) : TorusCircle) := by
  simpa only [zero_add] using (AddCircle.coe_add_period (p := (1 : ℝ)) 0)

private theorem torusLift_one_x (f : Torus.{u} → ℂ) (y : ℝ) :
    torusLift f (1,y) = torusLift f (0,y) := by
  simp only [torusLift, circle_one_eq_zero]

private theorem torusLift_one_y (f : Torus.{u} → ℂ) (x : ℝ) :
    torusLift f (x,1) = torusLift f (x,0) := by
  simp only [torusLift, circle_one_eq_zero]

set_option maxHeartbeats 2000000 in
private theorem transport_symmetric (f g : SmoothFunction 2 Torus.{u}) :
    inner ℂ (smoothToL2 torusMeasure.{u} (transportDifferential f)) (smoothToL2 torusMeasure.{u} g) =
      inner ℂ (smoothToL2 torusMeasure.{u} f) (smoothToL2 torusMeasure.{u} (transportDifferential g)) := by
  let F := torusLift.{u} f
  let G := torusLift.{u} g
  let a := fun p : ℝ × ℝ => (xSpeed p.1 : ℂ)
  let b := fun p : ℝ × ℝ => (xWeight p.1 : ℂ)
  have hF : ContDiff ℝ ∞ F := torusLift_smooth f
  have hG : ContDiff ℝ ∞ G := torusLift_smooth g
  have ha : Continuous a :=
    (Complex.continuous_ofReal.comp
      ((Complex.continuous_im.comp (fourier_real_smooth 1).continuous).div_const _)).comp continuous_fst
  have hb : Continuous b :=
    (Complex.continuous_ofReal.comp
      ((Complex.continuous_re.comp (fourier_real_smooth 1).continuous).div_const _)).comp continuous_fst
  let P := fun p => a p * conj (F p) * dy G p
  let Q := fun p => (a p * conj (dx F p) + b p * conj (F p)) * G p
  let P' := fun p => (2 * b p * conj (F p) + a p * conj (dx F p)) * dy G p +
    a p * conj (F p) * dx (dy G) p
  let Q' := fun p => (a p * conj (dx (dy F) p) + b p * conj (dy F p)) * G p +
    (a p * conj (dx F p) + b p * conj (F p)) * dy G p
  have cF := Complex.continuous_conj.comp hF.continuous
  have cdxF := Complex.continuous_conj.comp (dx_smooth hF).continuous
  have cdyF := Complex.continuous_conj.comp (dy_smooth hF).continuous
  have cxyF := Complex.continuous_conj.comp (dx_smooth (dy_smooth hF)).continuous
  have cdyG := (dy_smooth hG).continuous
  have cxyG := (dx_smooth (dy_smooth hG)).continuous
  have hP' : Continuous P' :=
    ((((continuous_const.mul hb).mul cF).add (ha.mul cdxF)).mul cdyG).add ((ha.mul cF).mul cxyG)
  have hQ' : Continuous Q' :=
    (((ha.mul cxyF).add (hb.mul cdyF)).mul hG.continuous).add (((ha.mul cdxF).add (hb.mul cF)).mul cdyG)
  have hP (x y : ℝ) : HasDerivAt (fun r => P (r,y)) (P' (x,y)) x := by
    have hA := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (xSpeed_hasDerivAt x)
    have hC := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (dx_hasDerivAt (hF.differentiable (by simp)) x y)
    have hD := dx_hasDerivAt ((dy_smooth hG).differentiable (by simp)) x y
    have hp := (hA.mul hC).mul hD
    change HasDerivAt (fun r => P (r,y)) _ x at hp
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat] at hp
    exact hp
  have hQ (x y : ℝ) : HasDerivAt (fun r => Q (x,r)) (Q' (x,y)) y := by
    have hC := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      (dy_hasDerivAt ((dx_smooth hF).differentiable (by simp)) x y)
    have hF' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      (dy_hasDerivAt (hF.differentiable (by simp)) x y)
    have hG' := dy_hasDerivAt (hG.differentiable (by simp)) x y
    have hq := ((hC.const_mul (a (x,y))).add (hF'.const_mul (b (x,y)))).mul hG'
    change HasDerivAt (fun r => Q (x,r))
      ((a (x,y) * conj (dy (dx F) (x,y)) + b (x,y) * conj (dy F (x,y))) * G (x,y) +
        (a (x,y) * conj (dx F (x,y)) + b (x,y) * conj (F (x,y))) * dy G (x,y)) y at hq
    rw [dx_dy_comm hF] at hq
    exact hq
  have hPerP (y : ℝ) : P (1,y) = P (0,y) := by
    have h : dy G (1,y) = dy G (0,y) :=
      (dy_hasDerivAt (hG.differentiable (by simp)) 1 y).unique
        ((funext (torusLift_one_x g)).symm ▸ dy_hasDerivAt (hG.differentiable (by simp)) 0 y)
    simp only [P, a, F, torusLift_one_x, h, xSpeed, circle_one_eq_zero]
  have hPerQ (x : ℝ) : Q (x,1) = Q (x,0) := by
    have h : dx F (x,1) = dx F (x,0) :=
      (dx_hasDerivAt (hF.differentiable (by simp)) x 1).unique
        ((funext (torusLift_one_y f)).symm ▸ dx_hasDerivAt (hF.differentiable (by simp)) x 0)
    simp only [Q, a, b, F, G, torusLift_one_y, h]
  have hcalc (p : ℝ × ℝ) :
      G p * conj (torusLift (transportDifferential f) p) -
      torusLift (transportDifferential g) p * conj (F p) =
      (2 * Real.pi : ℂ)⁻¹ * (P' p - Q' p) := by
    rw [transportDifferential_lift, transportDifferential_lift]
    change _ = _ * (P' p - Q' p)
    simp only [map_div₀, map_neg, map_add, map_mul, Complex.conj_ofReal,
      map_ofNat, F, G, a, b, P', Q']
    ring
  simp only [smoothToL2, ContinuousMap.inner_toLp, ContinuousMap.coe_mk]
  have hmap {h : Torus.{u} → ℂ} (hc : Continuous h) :
      (∫ p, h p ∂torusMeasure.{u}) = ∫ p, h (torusFromPair p) ∂unitSquareMeasure := by
    rw [← torusFromPair_measure.{u}.map_eq]
    exact integral_map torusFromPair_measure.{u}.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hmap (h := fun p : Torus.{u} => g p * conj (transportDifferential f p))
      (g.contMDiff.continuous.mul (Complex.continuous_conj.comp
        (transportDifferential f).contMDiff.continuous)),
    hmap (h := fun p : Torus.{u} => transportDifferential g p * conj (f p))
      ((transportDifferential g).contMDiff.continuous.mul
        (Complex.continuous_conj.comp f.contMDiff.continuous))]
  change (∫ p, G p * conj (torusLift (transportDifferential f) p) ∂unitSquareMeasure) =
    ∫ p, torusLift (transportDifferential g) p * conj (F p) ∂unitSquareMeasure
  apply sub_eq_zero.mp
  rw [← integral_sub
    (f := fun p => G p * conj (torusLift (transportDifferential f) p))
    (g := fun p => torusLift (transportDifferential g) p * conj (F p))
    (unitSquare_integrable (hG.continuous.mul (Complex.continuous_conj.comp (torusLift_smooth (transportDifferential f)).continuous)))
    (unitSquare_integrable ((torusLift_smooth (transportDifferential g)).continuous.mul
      (Complex.continuous_conj.comp hF.continuous)))]
  simp_rw [hcalc, integral_const_mul, integral_sub (unitSquare_integrable hP') (unitSquare_integrable hQ'),
    unitSquare_dx_integral_eq_zero hP' hP hPerP, unitSquare_dy_integral_eq_zero hQ' hQ hPerQ,
    sub_self, mul_zero]

end TransportSymmetry

section TransportGraph

private def smoothPairSet : Set (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}) :=
  Set.range fun f : SmoothFunction 2 Torus.{u} =>
    (smoothToL2 torusMeasure.{u} f, smoothToL2 torusMeasure.{u} (transportDifferential f))

private theorem smoothPairSet_linear :
    ∃ W : Submodule ℂ (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u}),
      (W : Set _) = smoothPairSet.{u} := by
  let F : C(Torus.{u}, ℂ) →L[ℂ] Hilbert torusMeasure.{u} := ContinuousMap.toLp 2 torusMeasure.{u} ℂ
  let C (f : SmoothFunction 2 Torus.{u}) : C(Torus.{u}, ℂ) := ⟨f, f.contMDiff.continuous⟩
  have hc (f : SmoothFunction 2 Torus.{u}) : smoothToL2 torusMeasure.{u} f = F (C f) := rfl
  have hD {f g : SmoothFunction 2 Torus.{u}} (a b : ℂ) (k : SmoothFunction 2 Torus.{u})
      (hk : ∀ x, k x = a * f x + b * g x) :
      C (transportDifferential k) = a • C (transportDifferential f) + b • C (transportDifferential g) := by
    have hs (q : SmoothFunction 2 Torus.{u}) := torus_smooth_lift q
    let d (c : ℂ) : ℂ →L[ℝ] ℂ := c • (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    have hlin (j : ℕ) (z : Coordinates 2) (v : Fin j → Coordinates 2) :
        iteratedFDeriv ℝ j (fun w => k (torusQuotient w)) z v =
          a * iteratedFDeriv ℝ j (fun w => f (torusQuotient w)) z v +
          b * iteratedFDeriv ℝ j (fun w => g (torusQuotient w)) z v := by
      have he : (fun w => k (torusQuotient w)) =
          d a ∘ (fun w => f (torusQuotient w)) + d b ∘ (fun w => g (torusQuotient w)) := by
        funext w
        exact hk _
      have hs' (c : ℂ) (q : SmoothFunction 2 Torus.{u}) :
          ContDiff ℝ j (d c ∘ fun w => q (torusQuotient w)) :=
        ((d c).contDiff.comp (hs q)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
      rw [he, iteratedFDeriv_add_apply (hs' a f).contDiffAt (hs' b g).contDiffAt,
        (d a).iteratedFDeriv_comp_left (hs f).contDiffAt (WithTop.coe_le_coe.mpr le_top),
        (d b).iteratedFDeriv_comp_left (hs g).contDiffAt (WithTop.coe_le_coe.mpr le_top)]
      rfl
    ext p
    change transportLift k (torusRepresentative p) =
      a * transportLift f (torusRepresentative p) + b * transportLift g (torusRepresentative p)
    simp only [transportLift, hlin, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
      apply Finset.sum_congr rfl <;> intro indices _ <;> ring
  have hcomb (a b : ℂ) (f g : SmoothFunction 2 Torus.{u}) :
      a • (smoothToL2 torusMeasure.{u} f, smoothToL2 torusMeasure.{u} (transportDifferential f)) +
      b • (smoothToL2 torusMeasure.{u} g, smoothToL2 torusMeasure.{u} (transportDifferential g)) ∈
        smoothPairSet.{u} := by
    let d (c : ℂ) : ℂ →L[ℝ] ℂ := c • (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    let k : SmoothFunction 2 Torus.{u} :=
      ⟨fun p => a * f p + b * g p, smooth_of_torus_lift
        (((d a).contDiff.comp (torus_smooth_lift f)).add ((d b).contDiff.comp (torus_smooth_lift g)))⟩
    have hC : C k = a • C f + b • C g := rfl
    refine ⟨k, Prod.ext ?_ ?_⟩
    · change smoothToL2 torusMeasure.{u} k =
        a • smoothToL2 torusMeasure.{u} f + b • smoothToL2 torusMeasure.{u} g
      simp only [hc, hC, map_add, map_smul]
    · change smoothToL2 torusMeasure.{u} (transportDifferential k) =
        a • smoothToL2 torusMeasure.{u} (transportDifferential f) +
        b • smoothToL2 torusMeasure.{u} (transportDifferential g)
      simp only [hc, hD a b k (fun _ => rfl), map_add, map_smul]
  let f₀ : SmoothFunction 2 Torus.{u} := ⟨fun _ => 0, contMDiff_const⟩
  refine ⟨{ carrier := smoothPairSet.{u}
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ }, rfl⟩
  · rintro p q ⟨f,rfl⟩ ⟨g,rfl⟩
    simpa only [one_smul] using hcomb 1 1 f g
  · simpa only [zero_smul, add_zero] using hcomb 0 0 f₀ f₀
  · rintro c p ⟨f,rfl⟩
    simpa only [zero_smul, add_zero] using hcomb c 0 f f₀

private theorem torusCore_le_smoothPairs :
    (torusCore.{u} : Set _) ⊆ smoothPairSet.{u} := by
  obtain ⟨W,hW⟩ := smoothPairSet_linear.{u}
  rw [← hW]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,f,hf,rfl⟩
  rw [hW]
  exact ⟨smoothModeProduct m f hf, rfl⟩

private theorem torusGenerator :
    ∃ A : Hilbert torusMeasure.{u} →ₗ.[ℂ] Hilbert torusMeasure.{u},
      IsSelfAdjoint A ∧ (A.graph : Set _) = closure smoothPairSet.{u} ∧
      IsEvolution A torusUnitary.{u} := by
  obtain ⟨A,hA,hgraph,hder⟩ := generator_from_core torusUnitary.{u}
    torusUnitary_zero torusUnitary_add torusUnitary_continuous torusCore.{u}
    torusCore_dense torusCore_deriv torusCore_invariant
  refine ⟨A,hA,le_antisymm ?_ ?_,
    torusUnitary_zero, torusUnitary_add, torusUnitary_continuous, hder⟩
  · exact hgraph.le.trans (closure_mono torusCore_le_smoothPairs)
  · apply hA.isClosed.closure_subset_iff.mpr
    rintro _ ⟨f,rfl⟩
    apply (hder _ _).mp
    apply adjoint_core_hasDerivAt torusUnitary.{u} torusUnitary_zero torusUnitary_add
      torusUnitary_continuous torusCore.{u} torusCore_dense torusCore_deriv torusCore_invariant
    rw [Submodule.mem_adjoint_iff]
    intro x y hxy
    obtain ⟨g,hg⟩ := torusCore_le_smoothPairs hxy
    have hx := congrArg Prod.fst hg
    have hy := congrArg Prod.snd hg
    change smoothToL2 torusMeasure.{u} g = x at hx
    change smoothToL2 torusMeasure.{u} (transportDifferential g) = y at hy
    rw [← hx, ← hy]
    exact sub_eq_zero.mpr (transport_symmetric g f)

end TransportGraph

section TorusCounterexample

private theorem torus_transport :
    ∃ (D : SmoothFunction 2 Torus.{u} → SmoothFunction 2 Torus.{u})
      (A : Hilbert torusMeasure.{u} →ₗ.[ℂ] Hilbert torusMeasure.{u})
      (U : ℝ → Hilbert torusMeasure.{u} ≃ₗᵢ[ℂ] Hilbert torusMeasure.{u}),
      IsDifferentialOperator D ∧ IsSelfAdjoint A ∧
      (A.graph : Set (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u})) =
        closure (Set.range (fun f : SmoothFunction 2 Torus.{u} =>
          (smoothToL2 torusMeasure.{u} f, smoothToL2 torusMeasure.{u} (D f)))) ∧
      IsEvolution A U ∧
      ∀ (t : ℝ) (m : ℤ), U t (modeL2.{u} m) =
        ContinuousMap.toLp 2 torusMeasure.{u} ℂ (evolvedMode t m) := by
  obtain ⟨A, hA, hgraph, hU⟩ := torusGenerator.{u}
  exact ⟨transportDifferential, A, torusUnitary, transportDifferential_isDifferentialOperator,
    hA, hgraph, hU, torusUnitary_evolvedMode⟩

private theorem torus_contradiction
    (h : ∀ (g : Metric 2 Torus.{u}), IsRiemannianVolume g torusMeasure.{u} →
      ∀ (D : SmoothFunction 2 Torus.{u} → SmoothFunction 2 Torus.{u}),
      IsDifferentialOperator D →
      ∀ (A : Hilbert torusMeasure.{u} →ₗ.[ℂ] Hilbert torusMeasure.{u}),
      IsSelfAdjoint A →
      (A.graph : Set (Hilbert torusMeasure.{u} × Hilbert torusMeasure.{u})) =
        closure (Set.range (fun f : SmoothFunction 2 Torus.{u} =>
          (smoothToL2 torusMeasure.{u} f, smoothToL2 torusMeasure.{u} (D f)))) →
      ∀ (U : ℝ → Hilbert torusMeasure.{u} ≃ₗᵢ[ℂ] Hilbert torusMeasure.{u}),
      IsEvolution A U →
      ∃ K : SmoothKernel 2 Torus.{u},
        HasKernel torusMeasure.{u} (fun f => U 4 (integralKernelOp torusMeasure.{u}
          geometricKernelC f)) K) : False := by
  obtain ⟨D, A, U, hD, hA, hc, hU, hm⟩ := torus_transport.{u}
  obtain ⟨K, hK⟩ := h torusMetric torus_metric_volume D hD A hA hc U hU
  refine no_continuous_kernel_of_unbounded torusMeasure.{u}
    (fun f => U 4 (integralKernelOp torusMeasure.{u} geometricKernelC f))
    origin (fun m => modeL2 m) (fun m => r^m • evolvedMode 4 m) 1
    (fun m => (modeL2_integral_norm (m : ℤ)).le) ?_ ?_ ⟨K, K.contMDiff.continuous⟩ hK
  · intro m
    rw [geometricKernel_mode, map_smul, hm, map_smul]
  · intro c
    obtain ⟨m, hm⟩ := exists_nat_gt c
    refine ⟨m, ?_⟩
    rw [evolvedMode_norm_origin]
    exact hm.trans_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358002.main) := by
  intro h
  refine torus_contradiction fun g hg D hD A hA hc U hU => ?_
  let T (q : SmoothKernel 2 Torus) := integralKernelOp torusMeasure ⟨q, q.contMDiff.continuous⟩
  have hT : ∀ q, HasKernel torusMeasure (T q) q :=
    fun q => integralKernelOp_hasKernel torusMeasure ⟨q, q.contMDiff.continuous⟩
  obtain ⟨K, _, hK, _, _⟩ := h (n := 2) g torusMeasure hg D hD A hA hc U hU T hT geometricKernel
  exact ⟨K 4, hK 4⟩

end TorusCounterexample
