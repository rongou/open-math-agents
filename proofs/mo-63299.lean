import OMAStatements.S_mo_63299

/- Crux. Let ω₁, ω₂ be any pair of real-linearly independent complex
periods, and write Λ = ℤω₁ + ℤω₂. For every complex normed space E, every
additive commutative group J equipped with a topology, every additive covering map
p : E → J, and every continuous H : ℂ × ℂ → E, assume that for every w
the function z ↦ H(z,w) is entire, that for every z,w one has
p(H(z,w)) = p(H(w,z)), and that for every z,w and every u ∈ Λ one has
p(H(z+u,w)) = p(H(z,w)). Then for every t with t+t ∈ Λ and every z,
p(H(z+t,z+t)) = p(H(z,z)).

The two diagonal divisors at z and z + ω₁/2 are distinct. If a product
isomorphism existed, this equality would make their projective coordinates
distinct at every z. The projection onto the first line along the second
would then have entire, Λ-periodic entries. Their constancy forces the
first line to be constant, a contradiction. -/

open Set Filter Function OMA.S_mo_63299
open scoped Manifold ContDiff Topology unitInterval

noncomputable section
namespace Mo63299

universe u

abbrev SmallTorus (L : PeriodPair) := ℂ ⧸ L.lattice.toAddSubgroup
abbrev Torus (L : PeriodPair) : Type u := ULift.{u} (SmallTorus L)

abbrev smallProj (L : PeriodPair) : ℂ →+ SmallTorus L :=
  QuotientAddGroup.mk' L.lattice.toAddSubgroup

abbrev proj (L : PeriodPair) : ℂ →+ Torus.{u} L :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp (smallProj L)

theorem proj_surjective (L : PeriodPair) : Surjective (proj.{u} L) :=
  AddEquiv.ulift.symm.surjective.comp QuotientAddGroup.mk_surjective

theorem proj_covering (L : PeriodPair) : IsCoveringMap (proj.{u} L) := by
  exact (AddSubgroup.isAddQuotientCoveringMap_of_comm L.lattice.toAddSubgroup
    (inferInstance : DiscreteTopology L.lattice).isDiscrete).isCoveringMap.homeomorph_comp
      Homeomorph.ulift.symm

instance (L : PeriodPair) : T2Space (Torus.{u} L) := by
  letI : IsClosed (X := ℂ) (L.lattice.toAddSubgroup : Set ℂ) := L.isClosed_lattice
  infer_instance

instance (L : PeriodPair) : ConnectedSpace (Torus.{u} L) :=
  (proj_surjective.{u} L).connectedSpace (proj_covering.{u} L).continuous

@[simp] theorem proj_eq_zero (L : PeriodPair) {z : ℂ} :
    proj.{u} L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    exact (QuotientAddGroup.eq_zero_iff z).mp (congr_arg ULift.down h)
  · intro h
    exact congr_arg ULift.up ((QuotientAddGroup.eq_zero_iff z).mpr h)

instance (L : PeriodPair) : CompactSpace (Torus.{u} L) := by
  constructor
  rw [← (proj_surjective.{u} L).range_eq]
  apply IsZLattice.isCompact_range_of_periodic L.lattice _ (proj_covering.{u} L).continuous
  intro z w hw
  rw [map_add, (proj_eq_zero.{u} L).mpr hw, add_zero]

abbrev localChart (L : PeriodPair) (z : ℂ) : OpenPartialHomeomorph (Torus.{u} L) ℂ :=
  (proj_covering.{u} L).isLocalHomeomorph.localInverseAt z

@[simp] theorem localChart_symm (L : PeriodPair) (z : ℂ) :
    ⇑(localChart.{u} L z).symm = proj.{u} L :=
  (proj_covering.{u} L).isLocalHomeomorph.localInverseAt_symm z

@[simp] theorem localChart_mem (L : PeriodPair) (z : ℂ) :
    proj.{u} L z ∈ (localChart.{u} L z).source :=
  (proj_covering.{u} L).isLocalHomeomorph.apply_self_mem_localInverseAt_source

theorem branch_eq {E : Type*} [NormedAddCommGroup E]
    {J : Type*} [AddCommGroup J] [TopologicalSpace J]
    {p : E →+ J} (hp : IsCoveringMap p) (a x : E)
    (hx : p x ∈ (hp.isLocalHomeomorph.localInverseAt a).source) :
    (fun y ↦ hp.isLocalHomeomorph.localInverseAt a (p y)) =ᶠ[𝓝 x]
      fun y ↦ y + (hp.isLocalHomeomorph.localInverseAt a (p x) - x) := by
  let b := hp.isLocalHomeomorph.localInverseAt a
  let f := fun y ↦ b (p y) - y
  have hmem : ∀ᶠ y in 𝓝 x, p y ∈ b.source :=
    hp.continuous.continuousAt.eventually (b.open_source.mem_nhds hx)
  have hc : ContinuousAt f x :=
    (((b.continuousAt hx).comp hp.continuous.continuousAt).sub continuousAt_id)
  have hzero : ∀ᶠ y in 𝓝 x, p (f y) = 0 := hmem.mono fun y hy ↦ by
    change p (b (p y) - y) = 0
    have hh := b.left_inv hy
    change (hp.isLocalHomeomorph.localInverseAt a).symm (b (p y)) = p y at hh
    rw [hp.isLocalHomeomorph.localInverseAt_symm] at hh
    rw [map_sub, hh, sub_self]
  obtain ⟨U, hU, hfx, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (f x)
  filter_upwards [hc.eventually (hU.mem_nhds hfx), hzero] with y hy hz
  have hfy := hinj hy hfx (hz.trans hzero.self_of_nhds.symm)
  change b (p y) - y = b (p x) - x at hfy
  exact (eq_add_of_sub_eq hfy).trans (add_comm _ _)

theorem localChart_eq (L : PeriodPair) (z x : ℂ)
    (hx : proj.{u} L x ∈ (localChart.{u} L z).source) :
    (fun y ↦ localChart.{u} L z (proj.{u} L y)) =ᶠ[𝓝 x]
      fun y ↦ y + (localChart.{u} L z (proj.{u} L x) - x) :=
  branch_eq (proj_covering.{u} L) z x hx

private def liftPoint (L : PeriodPair) (x : Torus.{u} L) : ℂ :=
  (proj_surjective.{u} L x).choose

@[simp] private theorem proj_liftPoint (L : PeriodPair) (x : Torus.{u} L) :
    proj.{u} L (liftPoint.{u} L x) = x := (proj_surjective.{u} L x).choose_spec

instance (L : PeriodPair) : ChartedSpace ℂ (Torus.{u} L) where
  atlas := range (localChart.{u} L)
  chartAt x := localChart.{u} L (liftPoint.{u} L x)
  mem_chart_source x := by
    simpa only [proj_liftPoint.{u}] using localChart_mem.{u} L (liftPoint.{u} L x)
  chart_mem_atlas x := mem_range_self _

theorem changeOfChart (L : PeriodPair) (z w : ℂ) :
    ContDiffOn ℂ ω ((localChart.{u} L z).symm ≫ₕ localChart.{u} L w)
      ((localChart.{u} L z).symm ≫ₕ localChart.{u} L w).source := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, localChart_symm.{u}] at hx
  apply ContDiffAt.contDiffWithinAt
  apply (contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
  change (fun y ↦ localChart.{u} L w ((localChart.{u} L z).symm y)) =ᶠ[𝓝 x] _
  rw [localChart_symm.{u}]
  exact localChart_eq.{u} L w x hx.2

instance (L : PeriodPair) : IsManifold ComplexModel ω (Torus.{u} L) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
  simpa only [mfld_simps] using changeOfChart.{u} L z w

theorem proj_hasMFDerivAt (L : PeriodPair) (z : ℂ) :
    HasMFDerivAt ComplexModel ComplexModel (proj.{u} L) z (ContinuousLinearMap.id ℂ ℂ) := by
  constructor
  · exact (proj_covering.{u} L).continuous.continuousAt
  have he := localChart_eq.{u} L (liftPoint.{u} L (proj.{u} L z)) z (mem_chart_source ℂ (proj.{u} L z))
  have hd := ((hasFDerivAt_id z : HasFDerivAt id (ContinuousLinearMap.id ℂ ℂ) z).add_const
    (localChart.{u} L (liftPoint.{u} L (proj.{u} L z)) (proj.{u} L z) - z)).congr_of_eventuallyEq he
  rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
  simp only [mfld_simps, ComplexModel, ModelWithCorners.range_eq_univ]
  exact hd.hasFDerivWithinAt

theorem localChart_hasMFDerivAt (L : PeriodPair) (z : ℂ) (x : Torus.{u} L)
    (hx : x ∈ (localChart.{u} L z).source) :
    HasMFDerivAt ComplexModel ComplexModel (localChart.{u} L z) x (ContinuousLinearMap.id ℂ ℂ) := by
  obtain ⟨w, rfl⟩ := proj_surjective.{u} L x
  have hd : MDifferentiableAt ComplexModel ComplexModel (localChart.{u} L z) (proj.{u} L w) :=
    mdifferentiableAt_atlas (mem_range_self z) hx
  have hc := hd.hasMFDerivAt.comp w (proj_hasMFDerivAt.{u} L w)
  have he := localChart_eq.{u} L z w hx
  have ha := ((hasFDerivAt_id w : HasFDerivAt id (ContinuousLinearMap.id ℂ ℂ) w).add_const
    (localChart.{u} L z (proj.{u} L w) - w)).congr_of_eventuallyEq he
  let D : ℂ →L[ℂ] ℂ := mfderiv ComplexModel ComplexModel (localChart.{u} L z) (proj.{u} L w)
  have hcd : HasFDerivAt (localChart.{u} L z ∘ proj.{u} L) D w := by
    have hc' : HasFDerivAt (localChart.{u} L z ∘ proj.{u} L)
        (D.comp (ContinuousLinearMap.id ℂ ℂ)) w := hc.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id] using hc'
  have hEq := HasFDerivAt.unique hcd ha
  exact hd.hasMFDerivAt.congr_mfderiv hEq

def invariantForm (L : PeriodPair) : HolomorphicOneForms (Torus.{u} L) :=
  ⟨fun _ ↦ ContinuousLinearMap.id ℂ ℂ, fun x ↦
    ⟨(localChart.{u} L (liftPoint.{u} L x)).source, (localChart.{u} L (liftPoint.{u} L x)).open_source,
      mem_chart_source ℂ x, localChart.{u} L (liftPoint.{u} L x),
      fun y hy ↦ localChart_hasMFDerivAt.{u} L _ y hy⟩⟩

theorem primitive_on_cover (L : PeriodPair) {s : Set (Torus.{u} L)} {f : Torus.{u} L → ℂ}
    {form : CovectorField (Torus.{u} L)} (hf : IsPrimitive s f form) (z : ℂ)
    (hz : proj.{u} L z ∈ s) :
    HasDerivAt (f ∘ proj.{u} L) (form (proj.{u} L z) (1 : ℂ)) z := by
  have hd := (hf (proj.{u} L z) hz).comp z (proj_hasMFDerivAt.{u} L z)
  let D : ℂ →L[ℂ] ℂ := form (proj.{u} L z)
  have hd' : HasFDerivAt (f ∘ proj.{u} L) D z := by
    have hd'' : HasFDerivAt (f ∘ proj.{u} L) (D.comp (ContinuousLinearMap.id ℂ ℂ)) z :=
      hd.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id] using hd''
  exact HasFDerivAt.hasDerivAt hd'

theorem periodic_entire_const (L : PeriodPair) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F}
    (hf : Differentiable ℂ f) (hp : ∀ z w, w ∈ L.lattice → f (z + w) = f z)
    (z w : ℂ) : f z = f w :=
  hf.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous hp).isBounded z w

theorem form_const (L : PeriodPair) (η : HolomorphicOneForms (Torus.{u} L))
    (x : Torus.{u} L) : (η.val x (1 : ℂ) : ℂ) = (η.val 0 (1 : ℂ) : ℂ) := by
  let a : ℂ → ℂ := fun z ↦ η.val (proj.{u} L z) (1 : ℂ)
  have ha : Differentiable ℂ a := by
    intro z
    obtain ⟨s, hs, hz, f, hf⟩ := η.property (proj.{u} L z)
    have hs' := hs.preimage (proj_covering.{u} L).continuous
    have hder : ∀ w ∈ proj.{u} L ⁻¹' s, HasDerivAt (f ∘ proj.{u} L) (a w) w :=
      fun w hw ↦ primitive_on_cover.{u} L hf w hw
    have hdiff : DifferentiableOn ℂ (f ∘ proj.{u} L) (proj.{u} L ⁻¹' s) :=
      fun w hw ↦ (hder w hw).differentiableAt.differentiableWithinAt
    have he : a =ᶠ[𝓝 z] deriv (f ∘ proj.{u} L) := by
      filter_upwards [hs'.mem_nhds hz] with w hw
      exact (hder w hw).deriv.symm
    exact ((hdiff.deriv hs' z hz).differentiableAt (hs'.mem_nhds hz)).congr_of_eventuallyEq he
  obtain ⟨z, rfl⟩ := proj_surjective.{u} L x
  have h := periodic_entire_const L ha (fun z w hw ↦ by
    rw [show a (z+w) = η.val (proj.{u} L (z+w)) (1 : ℂ) from rfl,
      map_add, (proj_eq_zero.{u} L).mpr hw, add_zero]) z 0
  change a z = (η.val 0 (1 : ℂ) : ℂ)
  rw [← map_zero (proj.{u} L)]
  exact h

def formLinearEquiv (L : PeriodPair) : ℂ ≃ₗ[ℂ] HolomorphicOneForms (Torus.{u} L) where
  toFun a := a • invariantForm.{u} L
  invFun η := η.val 0 (1 : ℂ)
  left_inv a := by change a * (1 : ℂ) = a; simp
  right_inv η := by
    apply Subtype.ext
    funext x
    apply ContinuousLinearMap.ext
    intro y
    let A : ℂ →L[ℂ] ℂ := η.val x
    let k : ℂ := η.val 0 (1 : ℂ)
    let v : ℂ := y
    have hy : A v = v * A 1 := by
      simpa using A.map_smul v (1 : ℂ)
    have hAx : A 1 = k := form_const.{u} L η x
    have hfinal : k * v = A v := by rw [hy, hAx, mul_comm]
    exact hfinal
  map_add' := fun a b ↦ add_smul a b _
  map_smul' := fun a b ↦ mul_smul a b _

def torusBasis (L : PeriodPair) : Module.Basis (Fin 1) ℂ (HolomorphicOneForms (Torus.{u} L)) :=
  (Module.Basis.singleton (Fin 1) ℂ).map (formLinearEquiv.{u} L)

@[simp] theorem torusBasis_apply (L : PeriodPair) (i : Fin 1) :
    torusBasis.{u} L i = invariantForm.{u} L := by
  simp only [torusBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (1 : ℂ) • invariantForm.{u} L = invariantForm.{u} L
  exact one_smul ℂ _


theorem primitive_difference_locally_constant {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → ℂ} (hf : ∀ x ∈ s, HasDerivAt f 0 x) {x : ℂ} (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun z hz ↦ (hf z (hball hz)).differentiableAt.differentiableWithinAt)
  · intro z hz
    have hdu : UniqueDiffWithinAt ℂ (Metric.ball x r) z :=
      Metric.isOpen_ball.uniqueDiffWithinAt hz
    simpa using (hf z (hball hz)).hasFDerivAt.hasFDerivWithinAt.fderivWithin hdu
  · exact hy
  · exact Metric.mem_ball_self hr

theorem integral_mem_lattice (L : PeriodPair) {x : Torus.{u} L} (γ : Path x x)
    {z : ℂ} (hz : HasPathIntegral γ (invariantForm.{u} L).val z) :
    z ∈ L.lattice := by
  obtain ⟨F, _, hF, hlocal⟩ := hz
  obtain ⟨Γ, hΓ, _⟩ :=
    (proj_covering.{u} L).exists_path_lifts γ.toContinuousMap (liftPoint.{u} L x)
      (by change γ 0 = proj.{u} L (liftPoint.{u} L x); rw [γ.source, proj_liftPoint.{u}])
  have hΓ' (t : I) : proj.{u} L (Γ t) = γ t := congr_fun hΓ t
  have hconst : IsLocallyConstant (fun t ↦ F t - Γ t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro t
    obtain ⟨s, f, hs, ht, hp, hlocal⟩ := hlocal t
    have hder : ∀ w ∈ proj.{u} L ⁻¹' s, HasDerivAt (fun w ↦ f (proj.{u} L w) - w) 0 w := by
      intro w hw
      have hd : HasDerivAt (f ∘ proj.{u} L) 1 w := primitive_on_cover.{u} L hp w hw
      have hh := hd.sub (hasDerivAt_id w)
      rw [sub_self] at hh
      exact hh
    have he := primitive_difference_locally_constant
      (hs.preimage (proj_covering.{u} L).continuous) hder (x := Γ t) (by
        change proj.{u} L (Γ t) ∈ s
        rwa [hΓ'])
    have he' := Γ.continuous.continuousAt.eventually he
    have hloc := hlocal.self_of_nhds
    filter_upwards [hlocal, he'] with u hu hu'
    change F u - Γ u = F t - Γ t
    rw [hu, hloc]
    simpa only [hΓ'] using hu'
  apply (proj_eq_zero.{u} L).mp
  have hh := hconst.apply_eq_of_preconnectedSpace 1 0
  have h : z = Γ 1 - Γ 0 := by
    change F 1 - Γ 1 = F 0 - Γ 0 at hh
    linear_combination hh - hF
  rw [h, map_sub, hΓ', hΓ', γ.source, γ.target, sub_self]

theorem periods_discrete (L : PeriodPair) :
    DiscreteTopology (periodLattice (torusBasis.{u} L)) := by
  let a : (Fin 1 → ℂ) →+ ℂ := (ContinuousLinearMap.proj (0 : Fin 1) :
    (Fin 1 → ℂ) →L[ℂ] ℂ).toAddMonoidHom
  have hsub : periodLattice (torusBasis.{u} L) ≤ L.lattice.toAddSubgroup.comap a := by
    apply (AddSubgroup.closure_le _).mpr
    rintro v ⟨x, γ, hv⟩
    change v 0 ∈ L.lattice
    apply integral_mem_lattice.{u} L γ
    simpa using hv 0
  apply DiscreteTopology.of_subset _ hsub
  change DiscreteTopology ((fun v : Fin 1 → ℂ ↦ v 0) ⁻¹' (L.lattice : Set ℂ))
  letI : DiscreteTopology (L.lattice : Set ℂ) := (inferInstance : DiscreteTopology L.lattice)
  exact DiscreteTopology.preimage_of_continuous_injective _ (continuous_apply 0)
    (fun _ _ h ↦ funext fun i ↦ by rwa [Subsingleton.elim i 0])

theorem periodic_diagonal_half (L : PeriodPair) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : Type*} [AddCommGroup J] [TopologicalSpace J]
    {p : F →+ J} (hp : IsCoveringMap p)
    {H : ℂ × ℂ → F} (hH : Continuous H)
    (hana : ∀ w : ℂ, Differentiable ℂ (fun z ↦ H (z,w)))
    (hsymm : ∀ z w, p (H (z,w)) = p (H (w,z)))
    (hper : ∀ z w u, u ∈ L.lattice → p (H (z + u,w)) = p (H (z,w)))
    {t : ℂ} (ht : t + t ∈ L.lattice) (z : ℂ) :
    p (H (z+t,z+t)) = p (H (z,z)) := by
  have hs (z w : ℂ) : H (z,w) = H (w,z) := by
    have h := hp.const_of_comp
      (g := fun a : ℂ × ℂ ↦ H a - H a.swap)
      (hH.sub (hH.comp continuous_swap))
      (fun a b ↦ by
        change p (H (a.1,a.2) - H (a.2,a.1)) = p (H (b.1,b.2) - H (b.2,b.1))
        simp [map_sub, hsymm a.1 a.2, hsymm b.1 b.2])
      (z,w) (0,0)
    exact sub_eq_zero.mp (h.trans (sub_self _))
  have hshift (u : ℂ) (hu : u ∈ L.lattice) (z w z' w' : ℂ) :
      H (z+u,w) - H (z,w) = H (z'+u,w') - H (z',w') := by
    exact hp.const_of_comp (g := fun a : ℂ × ℂ ↦ H (a.1+u,a.2) - H a)
      ((hH.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hH)
      (fun a b ↦ by simp [map_sub, hper _ _ _ hu]) (z,w) (z',w')
  have hsplit (z w : ℂ) : H (z,w) = H (z,0) + (H (0,w) - H (0,0)) := by
    have h := periodic_entire_const L ((hana w).sub (hana 0))
      (fun a u hu ↦ by
        change H (a+u,w) - H (a+u,0) = H (a,w) - H (a,0)
        calc
          _ = ((H (a+u,w) - H (a,w)) - (H (a+u,0) - H (a,0))) +
              (H (a,w) - H (a,0)) := by abel
          _ = _ := by rw [hshift u hu a w a 0, sub_self, zero_add]) z 0
    change H (z,w) - H (z,0) = H (0,w) - H (0,0) at h
    rw [← h]
    abel
  have hhalf (a b : ℂ) : H (a+t,0) - H (a,0) = H (b+t,0) - H (b,0) := by
    have hd : Differentiable ℂ (fun a : ℂ ↦ H (a+t,0) - H (a,0)) :=
      ((hana 0).comp (differentiable_id.add_const t)).sub (hana 0)
    apply periodic_entire_const L hd _ a b
    intro x u hu
    change H (x+u+t,0) - H (x+u,0) = H (x+t,0) - H (x,0)
    rw [show x+u+t = x+t+u by ring]
    calc
      _ = ((H (x+t+u,0) - H (x+t,0)) - (H (x+u,0) - H (x,0))) +
          (H (x+t,0) - H (x,0)) := by abel
      _ = _ := by rw [hshift u hu (x+t) 0 x 0, sub_self, zero_add]
  have hdiag : H (z+t,z+t) - H (z,z) = H (z+(t+t),0) - H (z,0) := by
    rw [hsplit (z+t) (z+t), hsplit z z, hs 0 (z+t), hs 0 z]
    calc
      _ = (H (z+t,0) - H (z,0)) + (H (z+t,0) - H (z,0)) := by abel
      _ = (H (z+t+t,0) - H (z+t,0)) + (H (z+t,0) - H (z,0)) := by
        rw [hhalf (z+t) z]
      _ = _ := by rw [add_assoc]; abel
  have h := congr_arg p hdiag
  rw [map_sub, map_sub, hper z 0 _ ht, sub_self] at h
  exact sub_eq_zero.mp h

end Mo63299

namespace Mo63299

abbrev V := ProjectiveCoordinates 1
abbrev P := Projectivization ℂ V

def affineCoord (j : Fin 2) (p : P) : V := fun i ↦ p.rep i / p.rep j

def affineDomain (j : Fin 2) : Set P := {p | p.rep j ≠ 0}

theorem exists_affineDomain (p : P) : ∃ j, p ∈ affineDomain j := by
  by_contra! h
  exact p.rep_nonzero (funext fun j ↦ by simpa [affineDomain] using h j)

theorem affineDomain_mk (x : V) (hx : x ≠ 0) (j : Fin 2) :
    Projectivization.mk ℂ x hx ∈ affineDomain j ↔ x j ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  change (Projectivization.mk ℂ x hx).rep j ≠ 0 ↔ _
  rw [← hc]
  change (c : ℂ) * x j ≠ 0 ↔ x j ≠ 0
  simp [c.ne_zero]

theorem affineCoord_mk (x : V) (hx : x ≠ 0) (i j : Fin 2) :
    affineCoord j (Projectivization.mk ℂ x hx) i = x i / x j := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  unfold affineCoord
  rw [← hc]
  change (c : ℂ) * x i / ((c : ℂ) * x j) = _
  exact mul_div_mul_left _ _ c.ne_zero

theorem affineCoord_ne_zero {p : P} {j : Fin 2} (hj : p ∈ affineDomain j) :
    affineCoord j p ≠ 0 := by
  intro h
  have hh := congr_fun h j
  change p.rep j / p.rep j = 0 at hh
  rw [div_self hj] at hh
  exact one_ne_zero hh

theorem mk_affineCoord {p : P} {j : Fin 2} (hj : p ∈ affineDomain j) :
    Projectivization.mk ℂ (affineCoord j p) (affineCoord_ne_zero hj) = p := by
  conv_rhs => rw [← p.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨(p.rep j)⁻¹, ?_⟩
  funext i
  change (p.rep j)⁻¹ * p.rep i = p.rep i / p.rep j
  rw [div_eq_mul_inv, mul_comm]

def wedge (u v : V) : ℂ := u 0 * v 1 - u 1 * v 0

theorem wedge_ne {p q : P} (hpq : p ≠ q) {u v : V} {hu : u ≠ 0} {hv : v ≠ 0}
    (hpu : Projectivization.mk ℂ u hu = p) (hqv : Projectivization.mk ℂ v hv = q) :
    wedge u v ≠ 0 := by
  intro h
  apply hpq
  rw [← hpu, ← hqv, Projectivization.mk_eq_mk_iff' ℂ]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      funext i
      fin_cases i <;> assumption
    have hu0 : u 0 = 0 := by
      simp only [wedge, hv0, mul_zero, sub_zero, mul_eq_zero] at h
      exact h.resolve_right hv1
    refine ⟨u 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · change u 1 / v 1 * v 0 = u 0
      rw [hv0, hu0, mul_zero]
    · change u 1 / v 1 * v 1 = u 1
      exact div_mul_cancel₀ _ hv1
  · refine ⟨u 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · change u 0 / v 0 * v 0 = u 0
      exact div_mul_cancel₀ _ hv0
    · change u 0 / v 0 * v 1 = u 1
      unfold wedge at h
      field_simp [hv0]
      linear_combination h

def entry (u v : V) (i j : Fin 2) : ℂ :=
  if j = 0 then u i * v 1 / wedge u v else -(u i * v 0) / wedge u v

theorem entry_rescale (u v : V) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (i j : Fin 2) :
    entry (a • u) (b • v) i j = entry u v i j := by
  have h : wedge (a • u) (b • v) = (a*b) * wedge u v := by
    simp only [wedge, Pi.smul_apply, smul_eq_mul]
    ring
  unfold entry
  rw [h]
  split <;> simp only [Pi.smul_apply, smul_eq_mul]
  · rw [show a * u i * (b * v 1) = (a*b) * (u i * v 1) by ring]
    exact mul_div_mul_left _ _ (mul_ne_zero ha hb)
  · rw [show -(a * u i * (b * v 0)) = (a*b) * -(u i * v 0) by ring]
    exact mul_div_mul_left _ _ (mul_ne_zero ha hb)

def lineEntry (p q : P) (i j : Fin 2) : ℂ := entry p.rep q.rep i j

theorem lineEntry_mk (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) (i j : Fin 2) :
    lineEntry (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) i j =
      entry u v i j := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold lineEntry
  rw [← ha, ← hb]
  exact entry_rescale u v a b a.ne_zero b.ne_zero i j

theorem entry_action (u v w : V) (i : Fin 2) :
    entry u v i 0 * w 0 + entry u v i 1 * w 1 =
      (wedge w v / wedge u v) * u i := by
  norm_num [entry, wedge]
  ring

theorem first_line_eq {p q p' q' : P} (hpq : p ≠ q)
    (h : ∀ i j, lineEntry p q i j = lineEntry p' q' i j) : p = p' := by
  have hn : wedge p.rep q.rep ≠ 0 := wedge_ne hpq p.mk_rep q.mk_rep
  rw [← p.mk_rep, ← p'.mk_rep, Projectivization.mk_eq_mk_iff' ℂ]
  refine ⟨wedge p.rep q'.rep / wedge p'.rep q'.rep, ?_⟩
  funext i
  change (wedge p.rep q'.rep / wedge p'.rep q'.rep) * p'.rep i = p.rep i
  unfold lineEntry at h
  rw [← entry_action, ← h i 0, ← h i 1, entry_action, div_self hn, one_mul]

end Mo63299

namespace Mo63299

universe u

abbrev PairModel := ModelWithCorners.pi (fun _ : Fin 2 ↦ ComplexModel)
abbrev JCoord := Fin 1 → ℂ
abbrev ProductModel := (modelWithCornersSelf ℂ JCoord).prod (modelWithCornersSelf ℂ V)
abbrev B (L : PeriodPair) := Jacobian (torusBasis.{u} L) × P
abbrev Q (L : PeriodPair) : (Fin 2 → Torus.{u} L) → OMA.S_mo_63299.SymmetricPower (Torus.{u} L) 2 :=
  Quotient.mk (permutationSetoid (Torus.{u} L) 2)
abbrev R (L : PeriodPair) := productProjection (torusBasis.{u} L) 1
abbrev jp (L : PeriodPair) : JCoord →+ Jacobian (torusBasis.{u} L) :=
  QuotientAddGroup.mk' (periodLattice (torusBasis.{u} L))

theorem jp_covering (L : PeriodPair) : IsCoveringMap (jp.{u} L) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm (periodLattice (torusBasis.{u} L))
    (periods_discrete.{u} L).isDiscrete).isCoveringMap

theorem cover_curve (L : PeriodPair) {u : ℂ → Fin 2 → ℂ} {z : ℂ}
    (hu : ∀ i, DifferentiableAt ℂ (fun x ↦ u x i) z) :
    MDifferentiableAt ComplexModel PairModel (fun x i ↦ proj.{u} L (u x i)) z := by
  rw [mdifferentiableAt_iff]
  refine ⟨continuousAt_pi.2 fun i ↦
    (proj_covering.{u} L).continuous.continuousAt.comp (hu i).continuousAt, ?_⟩
  apply DifferentiableAt.differentiableWithinAt
  have h : (extChartAt ComplexModel z) z = z := rfl
  rw [h]
  apply differentiableAt_pi.2
  intro i
  let b := localChart.{u} L (liftPoint.{u} L (proj.{u} L (u z i)))
  have hb : proj.{u} L (u z i) ∈ b.source := mem_chart_source ℂ _
  change DifferentiableAt ℂ (fun y ↦ b (proj.{u} L (u y i))) z
  apply ((hu i).add_const (b (proj.{u} L (u z i)) - u z i)).congr_of_eventuallyEq
  exact (hu i).continuousAt.eventually (localChart_eq.{u} L _ _ hb)

theorem tuple_swap (L : PeriodPair) (z w : ℂ) :
    Q.{u} L (![proj.{u} L z, proj.{u} L w]) = Q.{u} L (![proj.{u} L w, proj.{u} L z]) := by
  apply Quotient.sound
  refine ⟨Equiv.swap (0 : Fin 2) 1, ?_⟩
  funext i
  fin_cases i <;> simp [Function.comp_def, Equiv.swap_apply_def]

theorem lineEntry_differentiableAt {f g : ℂ → P} {z : ℂ}
    {a b : Fin 2} (ha : ∀ᶠ y in 𝓝 z, f y ∈ affineDomain a)
    (hb : ∀ᶠ y in 𝓝 z, g y ∈ affineDomain b)
    (hd : f z ≠ g z)
    (hf : ∀ i, DifferentiableAt ℂ (fun y ↦ affineCoord a (f y) i) z)
    (hg : ∀ i, DifferentiableAt ℂ (fun y ↦ affineCoord b (g y) i) z)
    (i j : Fin 2) :
    DifferentiableAt ℂ (fun y ↦ lineEntry (f y) (g y) i j) z := by
  have hw : wedge (affineCoord a (f z)) (affineCoord b (g z)) ≠ 0 :=
    wedge_ne hd (mk_affineCoord ha.self_of_nhds) (mk_affineCoord hb.self_of_nhds)
  have hw' : DifferentiableAt ℂ
      (fun y ↦ wedge (affineCoord a (f y)) (affineCoord b (g y))) z :=
    ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))
  have h : DifferentiableAt ℂ (fun y ↦ entry (affineCoord a (f y)) (affineCoord b (g y)) i j) z := by
    by_cases hj : j = 0
    · simp only [entry, if_pos hj]
      exact ((hf i).mul (hg 1)).div hw' hw
    · simp only [entry, if_neg hj]
      exact (((hf i).mul (hg 0)).neg).div hw' hw
  apply h.congr_of_eventuallyEq
  filter_upwards [ha, hb] with y hy hy'
  have hh := lineEntry_mk (affineCoord a (f y)) (affineCoord b (g y))
    (affineCoord_ne_zero hy) (affineCoord_ne_zero hy') i j
  rw [mk_affineCoord hy, mk_affineCoord hy'] at hh
  exact hh

end Mo63299

namespace Mo63299

universe u

abbrev Reps := JCoord × nonzeroCoordinates 1

theorem rep_coord_mdifferentiableAt (i : Fin 2) (x : Reps) :
    MDifferentiableAt ProductModel ComplexModel
      (fun y : Reps ↦ (y.2 : V) i) x := by
  have hv : MDifferentiableAt (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V)
      (fun y : nonzeroCoordinates 1 ↦ (y : V)) x.2 := by
    have hs : ContMDiff (modelWithCornersSelf ℂ V) (modelWithCornersSelf ℂ V) 1
        (fun y : nonzeroCoordinates 1 ↦ (y : V)) := contMDiff_subtype_val
    exact hs.contMDiffAt.mdifferentiableAt one_ne_zero
  have hi : MDifferentiableAt (modelWithCornersSelf ℂ V) ComplexModel
      (fun y : V ↦ y i) (x.2 : V) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((ContinuousLinearMap.proj i : V →L[ℂ] ℂ).differentiableAt)
  exact (hi.comp x.2 hv).comp x mdifferentiableAt_snd

theorem no_product (L : PeriodPair) :
    ¬ BiholomorphicQuotients PairModel ProductModel (Q.{u} L) (R.{u} L) := by
  intro h
  letI : TopologicalSpace (OMA.S_mo_63299.SymmetricPower (Torus.{u} L) 2) :=
    TopologicalSpace.coinduced (Q.{u} L) inferInstance
  letI : TopologicalSpace (B.{u} L) := TopologicalSpace.coinduced (R.{u} L) inferInstance
  obtain ⟨e, he⟩ := h
  have hQ : Continuous (Q.{u} L) := continuous_coinduced_rng
  let D (z w : ℂ) : Fin 2 → Torus.{u} L := ![proj.{u} L z, proj.{u} L w]
  let F (z w : ℂ) : B.{u} L := e (Q.{u} L (D z w))
  have hD : Continuous (fun a : ℂ × ℂ ↦ D a.1 a.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (proj_covering.{u} L).continuous.comp continuous_fst
    · exact (proj_covering.{u} L).continuous.comp continuous_snd
  have hF : Continuous (fun a : ℂ × ℂ ↦ F a.1 a.2) :=
    e.continuous.comp (hQ.comp hD)
  have hfst : Continuous (Prod.fst : B.{u} L → Jacobian (torusBasis.{u} L)) :=
    continuous_coinduced_dom.mpr ((jp_covering.{u} L).continuous.comp continuous_fst)
  let A : ℂ × ℂ → Jacobian (torusBasis.{u} L) := fun a ↦ (F a.1 a.2).1
  have hA : Continuous A := hfst.comp hF
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (A (0,0))
  obtain ⟨H, ⟨_, hH⟩, _⟩ :=
    (jp_covering.{u} L).existsUnique_continuousMap_lifts ⟨A, hA⟩ (0,0) a ha
  have hproj (z w : ℂ) : jp.{u} L (H (z,w)) = (F z w).1 := congr_fun hH (z,w)
  have hslice (w z : ℂ) :
      MDifferentiableAt ComplexModel PairModel (fun y ↦ D y w) z := by
    have hh : ∀ i : Fin 2, DifferentiableAt ℂ (fun y ↦ (![y,w] : Fin 2 → ℂ) i) z := by
      intro i
      fin_cases i
      · exact differentiableAt_id
      · exact differentiableAt_const w
    convert cover_curve.{u} L hh using 1
    funext y i
    fin_cases i <;> rfl
  have hdiag (d z : ℂ) :
      MDifferentiableAt ComplexModel PairModel (fun y ↦ D (y+d) (y+d)) z := by
    convert cover_curve.{u} L (u := fun y _ ↦ y+d) (z := z)
      (fun _ ↦ differentiableAt_id.add_const d) using 1
    funext y i
    fin_cases i <;> rfl
  have htransfer (U : Set (B.{u} L)) (hU : IsOpen U) (f : B.{u} L → ℂ)
      (hf : MDifferentiableOn ProductModel ComplexModel (f ∘ R.{u} L) (R.{u} L ⁻¹' U))
      (d : ℂ → Fin 2 → Torus.{u} L) (z : ℂ)
      (hd : MDifferentiableAt ComplexModel PairModel d z) (hz : e (Q.{u} L (d z)) ∈ U) :
      DifferentiableAt ℂ (fun y ↦ f (e (Q.{u} L (d y)))) z := by
    have hopen : IsOpen (Q.{u} L ⁻¹' (e ⁻¹' U)) := (hU.preimage e.continuous).preimage hQ
    have hfd := ((he U hU f).1 hf (d z) hz).mdifferentiableAt (hopen.mem_nhds hz)
    exact mdifferentiableAt_iff_differentiableAt.mp (hfd.comp z hd)
  have hana (w : ℂ) : Differentiable ℂ (fun z ↦ H (z,w)) := by
    intro z
    apply differentiableAt_pi.2
    intro i
    let p := jp_covering.{u} L
    let a := H (z,w)
    let b := p.isLocalHomeomorph.localInverseAt a
    let U : Set (B.{u} L) := Prod.fst ⁻¹' b.source
    let f : B.{u} L → ℂ := fun y ↦ b y.1 i
    have hz : F z w ∈ U := by
      change (F z w).1 ∈ b.source
      rw [← hproj]
      exact p.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have hU : IsOpen U := b.open_source.preimage hfst
    have hf : MDifferentiableOn ProductModel ComplexModel (f ∘ R.{u} L) (R.{u} L ⁻¹' U) := by
      intro x hx
      have hb : jp.{u} L x.1 ∈ b.source := hx
      have hEq := branch_eq p a x.1 hb
      have hd : DifferentiableAt ℂ (fun y ↦ b (jp.{u} L y) i) x.1 := by
        apply (((ContinuousLinearMap.proj i : JCoord →L[ℂ] ℂ).differentiableAt).comp x.1
          (differentiableAt_id.add_const (b (jp.{u} L x.1) - x.1))).congr_of_eventuallyEq
        exact hEq.mono fun y hy ↦ congr_fun hy i
      have hm : MDifferentiableAt (modelWithCornersSelf ℂ JCoord) ComplexModel
          (fun y ↦ b (jp.{u} L y) i) x.1 := mdifferentiableAt_iff_differentiableAt.mpr hd
      exact (hm.comp x mdifferentiableAt_fst).mdifferentiableWithinAt
    have hfd := htransfer U hU f hf _ z (hslice w z) hz
    apply hfd.congr_of_eventuallyEq
    have hc : Continuous (fun y ↦ H (y,w)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    have hh : a ∈ b.target := p.isLocalHomeomorph.self_mem_localInverseAt_target
    filter_upwards [hc.continuousAt.eventually (b.open_target.mem_nhds hh)] with y hy
    change H (y,w) i = b (F y w).1 i
    rw [← hproj]
    have hb := b.right_inv hy
    change b ((p.isLocalHomeomorph.localInverseAt a).symm (H (y,w))) = H (y,w) at hb
    rw [p.isLocalHomeomorph.localInverseAt_symm] at hb
    exact (congr_fun hb i).symm
  have hper (z u : ℂ) (hu : u ∈ L.lattice) : proj.{u} L (z + u) = proj.{u} L z := by
    rw [map_add, (proj_eq_zero.{u} L).mpr hu, add_zero]
  let t : ℂ := L.ω₁ / 2
  have ht : t + t ∈ L.lattice := by
    change L.ω₁ / 2 + L.ω₁ / 2 ∈ L.lattice
    rw [show L.ω₁ / 2 + L.ω₁ / 2 = L.ω₁ by ring]
    exact L.ω₁_mem_lattice
  have hhalf (z : ℂ) : (F (z+t) (z+t)).1 = (F z z).1 := by
    rw [← hproj, ← hproj]
    apply periodic_diagonal_half L (jp_covering.{u} L) H.continuous hana _ _ ht
    · intro x y
      rw [hproj, hproj]
      exact congr_arg (fun s ↦ (e s).1) (tuple_swap.{u} L x y)
    · intro x y u hu
      rw [hproj, hproj]
      change (e (Q.{u} L (![proj.{u} L (x+u), proj.{u} L y]))).1 =
        (e (Q.{u} L (![proj.{u} L x, proj.{u} L y]))).1
      rw [hper x u hu]
  have hne (z : ℂ) : (F z z).2 ≠ (F (z+t) (z+t)).2 := by
    intro h
    have heq : Q.{u} L (D z z) = Q.{u} L (D (z+t) (z+t)) :=
      e.injective (Prod.ext (hhalf z).symm h)
    obtain ⟨perm, hperm⟩ := Quotient.exact heq
    have hh := congr_fun hperm 0
    change proj.{u} L (z+t) = D z z (perm 0) at hh
    have hsame (i : Fin 2) : D z z i = proj.{u} L z := by
      fin_cases i <;> rfl
    rw [hsame, map_add] at hh
    have ht0 := add_left_cancel (hh.trans (add_zero _).symm)
    exact L.ω₁_div_two_notMem_lattice ((proj_eq_zero.{u} L).mp ht0)
  have haff (j : Fin 2) : IsOpen ((Prod.snd : B.{u} L → P) ⁻¹' affineDomain j) := by
    apply isOpen_coinduced.mpr
    have hh : R.{u} L ⁻¹' ((Prod.snd : B.{u} L → P) ⁻¹' affineDomain j) =
        (fun x : Reps ↦ (x.2 : V) j) ⁻¹' {0}ᶜ := by
      ext x
      exact affineDomain_mk _ x.2.property j
    rw [hh]
    exact isOpen_compl_singleton.preimage
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  let G (d z : ℂ) : P := (F (z+d) (z+d)).2
  have hG (d z : ℂ) (j : Fin 2) (hj : G d z ∈ affineDomain j) :
      (∀ᶠ y in 𝓝 z, G d y ∈ affineDomain j) ∧
      ∀ i, DifferentiableAt ℂ (fun y ↦ affineCoord j (G d y) i) z := by
    constructor
    · have hc := e.continuous.continuousAt.comp (hQ.continuousAt.comp (hdiag d z).continuousAt)
      exact hc.eventually ((haff j).mem_nhds hj)
    · intro i
      apply htransfer _ (haff j) (fun x ↦ affineCoord j x.2 i) _ _ z (hdiag d z) hj
      intro x hx
      have hx' : (x.2 : V) j ≠ 0 := (affineDomain_mk _ x.2.property j).1 hx
      have hm := (rep_coord_mdifferentiableAt i x).div (rep_coord_mdifferentiableAt j x) hx'
      apply hm.mdifferentiableWithinAt.congr_of_mem
      · intro y _
        exact affineCoord_mk _ y.2.property i j
      · exact hx
  have hne' (z : ℂ) : G 0 z ≠ G t z := by simpa [G] using hne z
  have hperiod (d z u : ℂ) (hu : u ∈ L.lattice) : G d (z+u) = G d z := by
    have hx : proj.{u} L (z+u+d) = proj.{u} L (z+d) := by
      rw [show z+u+d = (z+d)+u by ring, hper _ u hu]
    unfold G F D
    rw [hx]
  apply hne' 0
  have hzero : G 0 t = G t 0 := by simp [G]
  rw [← hzero]
  apply first_line_eq (hne' 0) (q' := G t t)
  intro i j
  apply periodic_entire_const L (f := fun z ↦ lineEntry (G 0 z) (G t z) i j) _ _ 0 t
  · intro z
    obtain ⟨a, ha⟩ := exists_affineDomain (G 0 z)
    obtain ⟨b, hb⟩ := exists_affineDomain (G t z)
    exact lineEntry_differentiableAt (hG 0 z a ha).1 (hG t z b hb).1 (hne' z)
      (hG 0 z a ha).2 (hG t z b hb).2 i j
  · intro z u hu
    rw [hperiod 0 z u hu, hperiod t z u hu]

end Mo63299

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_63299.main) := by
  intro h
  let L : PeriodPair := ⟨1, Complex.I, by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent⟩
  apply Mo63299.no_product L
  exact h _ 1 2 (Mo63299.torusBasis L) (by norm_num)
