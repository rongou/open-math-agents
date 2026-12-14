import OMAStatements.S_mo_59399

/-
Crux. For every Γ : TriangleRealization and D : Subgroup PSL(2, ℝ),
if Γ.embedding.range ≤ D and D has the discrete subspace topology,
then D = Γ.embedding.range.

Conjugate the fixed point of the product c = ab to i. Write β for the
rotation multiplier of c and H(z) for cosh(dist(z, i)). The order-two
and order-three relations give (1 - Re β) (H(ai) + 1) = 1. A smallest
positive orbit displacement below H(ai) would shrink under g ↦ gcg⁻¹,
contrary to finiteness of bounded orbit sublevels. The rotations of ai
supply a closer orbit point whenever H(z) ≥ H(ai).
-/

open scoped MatrixGroups UpperHalfPlane Manifold ContDiff Topology
open OMA.S_mo_59399

namespace Mo59399

open Set Filter Function Topology Matrix
private abbrev pslQuotient : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' _
private theorem pslQuotient_smul (g : SL(2, ℝ)) (z : ℍ) :
    pslQuotient g • z = g • z := rfl

private theorem continuousSMulPSL : ContinuousSMul PSL(2, ℝ) ℍ := by
  constructor
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  exact (continuous_smul : Continuous (fun p : SL(2, ℝ) × ℍ => p.1 • p.2))

private theorem isProperMapPSLSmulI : IsProperMap (fun g : PSL(2, ℝ) => g • UpperHalfPlane.I) := by
  letI := continuousSMulPSL
  refine isProperMap_iff_isCompact_preimage.mpr ⟨by fun_prop, fun K hK => ?_⟩
  have h₁ := (UpperHalfPlane.isProperMap_smul_I.isCompact_preimage hK).image
    (QuotientGroup.continuous_mk : Continuous pslQuotient)
  change IsCompact (Set.image pslQuotient _) at h₁
  rwa [show (fun g : SL(2, ℝ) => g • UpperHalfPlane.I) =
      (fun g : PSL(2, ℝ) => g • UpperHalfPlane.I) ∘ pslQuotient from rfl,
    Set.preimage_comp, Set.image_preimage_eq _ (show Surjective pslQuotient from QuotientGroup.mk_surjective)] at h₁

private theorem isometricSMulPSL : IsIsometricSMul PSL(2, ℝ) ℍ :=
  ⟨fun g => by
    obtain ⟨m, rfl⟩ := (QuotientGroup.mk_surjective (s := Subgroup.center SL(2, ℝ))) g
    exact isometry_smul ℍ m⟩

private theorem faithfulSMulPSL : FaithfulSMul PSL(2, ℝ) ℍ where
  eq_of_smul_eq_smul h := ProjectiveSpecialLinearGroup.toPGL_injective
    (FaithfulSMul.eq_of_smul_eq_smul h)

private theorem center_isClosed : IsClosed (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) := by
  have h : (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) =
      ⋂ g : SL(2, ℝ), {m | g * m = m * g} := by
    ext m
    simp [Subgroup.mem_center_iff]
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

private theorem properlyDiscontinuousPSL (K : Subgroup PSL(2, ℝ)) [DiscreteTopology K] :
    ProperlyDiscontinuousSMul K ℍ := by
  letI := continuousSMulPSL
  letI : MulAction.IsPretransitive PSL(2, ℝ) ℍ := ⟨fun z w => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) z w
    exact ⟨pslQuotient g, hg⟩⟩
  letI : ProperSMul PSL(2, ℝ) ℍ :=
    MulAction.properSMul_of_proper_orbitMap isProperMapPSLSmulI
  letI := center_isClosed
  haveI : IsClosed (K : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discrete
  rw [properlyDiscontinuousSMul_iff_properSMul]
  infer_instance

private theorem subgroupDiscrete {D K : Subgroup PSL(2, ℝ)} (h : K ≤ D)
    [DiscreteTopology D] : DiscreteTopology K := by
  apply DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion h)
  · exact continuous_subtype_val.subtype_mk _
  · exact Subgroup.inclusion_injective h

private theorem covering (Γ : TriangleRealization) {K : Subgroup PSL(2, ℝ)}
    (hK : K ≤ Γ.embedding.range) (hf : ActsFreely K) : IsCoveringMap (project K) := by
  letI := Γ.discrete
  letI := continuousSMulPSL
  letI := subgroupDiscrete hK
  letI := properlyDiscontinuousPSL K
  letI : IsCancelSMul K ℍ := isCancelSMul_iff_eq_one_of_smul_eq.mpr hf
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := K)).isCoveringMap


private theorem project_smul (K : Subgroup PSL(2, ℝ)) (g : K) (z : ℍ) :
    project K (g • z) = project K z :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)

private theorem project_eq {K : Subgroup PSL(2, ℝ)} {x y : ℍ}
    (h : project K x = project K y) : ∃ g : K, g • y = x :=
  MulAction.mem_orbit_iff.mp (Quotient.eq''.mp h)

private theorem continuous_project (K : Subgroup PSL(2, ℝ)) : Continuous (project K) :=
  continuous_quot_mk

private theorem surjective_project (K : Subgroup PSL(2, ℝ)) : Surjective (project K) :=
  Quotient.mk_surjective

private theorem quotientHolomorphic_continuous {K L : Subgroup PSL(2, ℝ)}
    {f : OrbitQuotient K → OrbitQuotient L} (hf : QuotientHolomorphic f) : Continuous f := by
  have hp : IsQuotientMap (project K) := isQuotientMap_quotient_mk'
  apply hp.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨lift, hlift, he⟩ := hf z
  exact ((continuous_project L).continuousAt.comp hlift.continuousAt).congr he

private theorem contMDiff_smul_psl (g : PSL(2, ℝ)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => g • z) := by
  obtain ⟨m, rfl⟩ := (show Surjective pslQuotient from QuotientGroup.mk_surjective) g
  exact UpperHalfPlane.contMDiff_smul (g := SpecialLinearGroup.mapGL ℝ m) (by simp)

private theorem holomorphic_lift {K L : Subgroup PSL(2, ℝ)}
    {f : OrbitQuotient K → OrbitQuotient L} (hf : QuotientHolomorphic f)
    (hl : IsCoveringMap (project L)) (u : C(ℍ, ℍ))
    (hu : project L ∘ u = f ∘ project K) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u := by
  intro z
  obtain ⟨v, hv, he⟩ := hf z
  have he' : ∀ᶠ w in 𝓝 z, project L (v w) = project L (u w) := by
    filter_upwards [he] with w hw
    exact hw.trans (congrFun hu w).symm
  obtain ⟨g, hg⟩ := project_eq (mem_of_mem_nhds he').symm
  let w : ℍ → ℍ := fun x => g • v x
  have hw : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω w z := (contMDiff_smul_psl g).contMDiffAt.comp z hv
  obtain ⟨U, hU, hz, hinj⟩ := hl.isLocalHomeomorph.isLocallyInjective (u z)
  have h₁ : ∀ᶠ x in 𝓝 z, u x ∈ U :=
    u.continuous.continuousAt.eventually_mem (hU.mem_nhds hz)
  have hz' : w z ∈ U := by change g • v z ∈ U; rwa [hg]
  have h₂ : ∀ᶠ x in 𝓝 z, w x ∈ U :=
    hw.continuousAt.eventually_mem (hU.mem_nhds hz')
  apply hw.congr_of_eventuallyEq
  filter_upwards [h₁, h₂, he'] with x hx₁ hx₂ he'x
  exact hinj hx₁ hx₂ (he'x.symm.trans (project_smul L g (v x)).symm)

private theorem lift_equiv {K L : Subgroup PSL(2, ℝ)}
    (ck : IsCoveringMap (project K)) (cl : IsCoveringMap (project L))
    (e : Biholomorphism K L) :
    ∃ u v : C(ℍ, ℍ), Function.LeftInverse v u ∧ Function.RightInverse v u ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω v ∧
      project L ∘ u = e.1 ∘ project K ∧ project K ∘ v = e.1.symm ∘ project L := by
  let a := UpperHalfPlane.I
  obtain ⟨b, hb⟩ := surjective_project L (e.1 (project K a))
  let f : C(ℍ, OrbitQuotient L) := ⟨e.1 ∘ project K,
    (quotientHolomorphic_continuous e.2.1).comp (continuous_project K)⟩
  let f' : C(ℍ, OrbitQuotient K) := ⟨e.1.symm ∘ project L,
    (quotientHolomorphic_continuous e.2.2).comp (continuous_project L)⟩
  have hb' : project K a = f' b := by
    change project K a = e.1.symm (project L b)
    rw [hb, Equiv.symm_apply_apply]
  obtain ⟨u, ⟨hu₀, hu⟩, _⟩ := cl.existsUnique_continuousMap_lifts f a b hb
  obtain ⟨v, ⟨hv₀, hv⟩, _⟩ := ck.existsUnique_continuousMap_lifts f' b a hb'
  have hu' (z : ℍ) : project L (u z) = e.1 (project K z) := congrFun hu z
  have hv' (z : ℍ) : project K (v z) = e.1.symm (project L z) := congrFun hv z
  have hleft : (v : ℍ → ℍ) ∘ u = id := by
    refine ck.eq_of_comp_eq (v.continuous.comp u.continuous) continuous_id ?_ a ?_
    · funext z
      simp [Function.comp_def, hv', hu']
    · change v (u a) = a
      rw [hu₀, hv₀]
  have hright : (u : ℍ → ℍ) ∘ v = id := by
    refine cl.eq_of_comp_eq (u.continuous.comp v.continuous) continuous_id ?_ b ?_
    · funext z
      simp [Function.comp_def, hv', hu']
    · change u (v b) = b
      rw [hv₀, hu₀]
  exact ⟨u, v, congrFun hleft, congrFun hright,
    holomorphic_lift e.2.1 cl u hu, holomorphic_lift e.2.2 ck v hv, hu, hv⟩

private theorem lift_equivariant {K L : Subgroup PSL(2, ℝ)}
    (cl : IsCoveringMap (project L)) {f : OrbitQuotient K → OrbitQuotient L}
    (u : C(ℍ, ℍ)) (hu : project L ∘ u = f ∘ project K) (a : K) :
    ∃ b : L, ∀ z : ℍ, u (a • z) = b • u z := by
  have hu' (z : ℍ) : project L (u z) = f (project K z) := congrFun hu z
  let z₀ := UpperHalfPlane.I
  obtain ⟨b, hb⟩ : ∃ b : L, b • u z₀ = u (a • z₀) := project_eq (by
    rw [hu', hu', project_smul])
  refine ⟨b, congrFun (cl.eq_of_comp_eq (g₁ := fun z => u (a • z))
    (g₂ := fun z => b • u z) ?_ ?_ ?_ z₀ hb.symm)⟩
  · exact u.continuous.comp (contMDiff_smul_psl a).continuous
  · exact (contMDiff_smul_psl b).continuous.comp u.continuous
  · funext z
    change project L (u (a • z)) = project L (b • u z)
    rw [project_smul, hu', hu', project_smul]

private theorem conjugate_le {K L : Subgroup PSL(2, ℝ)}
    (cl : IsCoveringMap (project L)) {f : OrbitQuotient K → OrbitQuotient L}
    (u : C(ℍ, ℍ)) (hu : project L ∘ u = f ∘ project K)
    (g : PSL(2, ℝ)) (hg : ∀ z : ℍ, u z = g • z) :
    K.map (MulAut.conj g) ≤ L := by
  letI := faithfulSMulPSL
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ := lift_equivariant cl u hu ⟨a, ha⟩
  have h : g * a = (b : PSL(2, ℝ)) * g := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ℍ)
    intro z
    simpa only [mul_smul, hg] using (show u (a • z) = (b : PSL(2, ℝ)) • u z from hb z)
  change g * a * g⁻¹ ∈ L
  rw [h, mul_assoc, mul_inv_cancel, mul_one]
  exact b.property

open scoped MatrixGroups UpperHalfPlane Manifold ContDiff Topology
open OMA.S_mo_59399
open Set Filter Function Topology Matrix
open Complex (I)

private noncomputable def cayley (z : ℂ) : ℂ := (z - I) / (z + I)
private noncomputable def uncayley (w : ℂ) : ℂ := I * (1 + w) / (1 - w)

private theorem add_I_ne_zero {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := by
  intro he
  have h := congrArg Complex.im he
  simp at h
  linarith

private theorem cayley_norm_lt_one {z : ℂ} (hz : 0 < z.im) : ‖cayley z‖ < 1 := by
  rw [cayley, norm_div, div_lt_one (norm_pos_iff.mpr (add_I_ne_zero hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im,
    Complex.I_im, Complex.add_re, add_zero, Complex.add_im]
  nlinarith

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have hh := sub_eq_zero.mp h
  rw [← hh, norm_one] at hw
  exact (lt_irrefl _) hw

private theorem uncayley_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (uncayley w).im := by
  have h₁ : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr
    (one_sub_ne_zero_of_norm_lt_one hw)
  have h₂ : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  simp only [uncayley, Complex.div_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
    Complex.one_im, Complex.one_re, zero_mul, one_mul, zero_add, zero_sub]
  rw [← sub_div]
  apply div_pos _ h₁
  simp only [Complex.normSq_apply] at h₂
  nlinarith

private theorem uncayley_cayley {z : ℂ} (hz : 0 < z.im) : uncayley (cayley z) = z := by
  have h₁ := add_I_ne_zero hz
  have h₂ := one_sub_ne_zero_of_norm_lt_one (cayley_norm_lt_one hz)
  unfold cayley at h₂
  unfold uncayley cayley
  field_simp
  linear_combination 0 * Complex.I_mul_I

private theorem cayley_uncayley {w : ℂ} (hw : ‖w‖ < 1) : cayley (uncayley w) = w := by
  have h₁ := one_sub_ne_zero_of_norm_lt_one hw
  have h₂ := add_I_ne_zero (uncayley_im_pos hw)
  unfold uncayley at h₂
  unfold cayley uncayley
  field_simp
  ring

private noncomputable def diskMap (u : ℍ → ℍ) (w : ℂ) : ℂ :=
  cayley (u (UpperHalfPlane.ofComplex (uncayley w)) : ℂ)

private theorem diskMap_norm (u : ℍ → ℍ) (w : ℂ) : ‖diskMap u w‖ < 1 :=
  cayley_norm_lt_one (u _).im_pos

private theorem diskMap_cayley (u : ℍ → ℍ) (z : ℍ) :
    diskMap u (cayley z) = cayley (u z) := by
  rw [diskMap, uncayley_cayley z.im_pos, UpperHalfPlane.ofComplex_apply]

private theorem diskMap_zero {u : ℍ → ℍ} (h : u UpperHalfPlane.I = UpperHalfPlane.I) :
    diskMap u 0 = 0 := by
  have hz : cayley I = 0 := by simp [cayley]
  simpa only [UpperHalfPlane.coe_I, h, hz] using diskMap_cayley u UpperHalfPlane.I

private theorem diskMap_differentiable {u : ℍ → ℍ}
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u) :
    DifferentiableOn ℂ (diskMap u) (Metric.ball 0 1) := by
  let uc := fun z : ℍ => (u z : ℂ)
  have huc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) uc :=
    UpperHalfPlane.mdifferentiable_coe.comp (hu.mdifferentiable (by decide))
  intro w hw
  have hwm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hpos := uncayley_im_pos hwm
  have hd : DifferentiableAt ℂ (uc ∘ UpperHalfPlane.ofComplex) (uncayley w) :=
    ((UpperHalfPlane.mdifferentiable_iff.mp huc) _ hpos).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hpos)
  have hh : DifferentiableAt ℂ uncayley w := by
    unfold uncayley
    fun_prop (disch := exact one_sub_ne_zero_of_norm_lt_one hwm)
  have hj : DifferentiableAt ℂ cayley (uc (UpperHalfPlane.ofComplex (uncayley w))) := by
    unfold cayley
    fun_prop (disch := exact add_I_ne_zero (u _).im_pos)
  have hd' : DifferentiableAt ℂ (fun x : ℂ => uc (UpperHalfPlane.ofComplex (uncayley x))) w :=
    hd.comp w hh
  exact (hj.comp w hd').differentiableWithinAt

private theorem diskMap_comp {u v : ℍ → ℍ} (hinv : LeftInverse v u)
    {w : ℂ} (hw : ‖w‖ < 1) : diskMap v (diskMap u w) = w := by
  let z : ℍ := ⟨uncayley w, uncayley_im_pos hw⟩
  have hz : cayley z = w := cayley_uncayley hw
  rw [← hz, diskMap_cayley, diskMap_cayley, hinv, hz]

private theorem diskMap_eq_mul {u v : ℍ → ℍ}
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u) (hv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω v)
    (hu₀ : u UpperHalfPlane.I = UpperHalfPlane.I) (hv₀ : v UpperHalfPlane.I = UpperHalfPlane.I)
    (hinv : LeftInverse v u) :
    ∃ k : ℂ, ‖k‖ = 1 ∧ ∀ w : ℂ, ‖w‖ < 1 → diskMap u w = k * w := by
  have maps (t : ℍ → ℍ) (ht : t UpperHalfPlane.I = UpperHalfPlane.I) :
      MapsTo (diskMap t) (Metric.ball 0 1) (Metric.closedBall (diskMap t 0) 1) := by
    intro x _
    rw [diskMap_zero ht, Metric.mem_closedBall, dist_zero_right]
    exact (diskMap_norm t x).le
  have norm_le (t : ℍ → ℍ) (ht : t UpperHalfPlane.I = UpperHalfPlane.I)
      (hd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω t) (w : ℂ) (hw : ‖w‖ < 1) :
      ‖diskMap t w‖ ≤ ‖w‖ := by
    have hb : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    simpa only [diskMap_zero ht, dist_zero_right] using
      Complex.dist_le_dist_of_mapsTo_ball (diskMap_differentiable hd) (maps t ht) hb
  have norm_eq (w : ℂ) (hw : ‖w‖ < 1) : ‖diskMap u w‖ = ‖w‖ :=
    (norm_le u hu₀ hu w hw).antisymm (by
      simpa only [diskMap_comp hinv hw] using norm_le v hv₀ hv _ (diskMap_norm u w))
  let w₀ : ℂ := 1 / 2
  have hw₀ : ‖w₀‖ < 1 := by norm_num [w₀, norm_div]
  have hw₀' : w₀ ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
  have hne : w₀ ≠ 0 := by norm_num [w₀]
  let k := dslope (diskMap u) 0 w₀
  have hk : ‖k‖ = 1 := by
    rw [show k = dslope (diskMap u) 0 w₀ from rfl, dslope_of_ne _ hne, slope_def_module,
      sub_zero, diskMap_zero hu₀, sub_zero, norm_smul, norm_inv, norm_eq w₀ hw₀,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have heq : ‖dslope (diskMap u) 0 w₀‖ = (1 : ℝ) / 1 := by simpa using hk
  have h := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
    (diskMap_differentiable hu) (maps u hu₀) hw₀' heq
  refine ⟨k, hk, fun w hw => ?_⟩
  have hw' : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  simpa [diskMap_zero hu₀, k, smul_eq_mul, mul_comm] using h hw'

private noncomputable def rotationMatrix (α : ℂ) (hα : ‖α‖ = 1) : SL(2, ℝ) := by
  have hnorm : α.re ^ 2 + α.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, hα, pow_two] using Complex.normSq_eq_norm_sq α
  exact ⟨!![α.re, α.im; -α.im, α.re], by
    rw [Matrix.det_fin_two]
    change α.re * α.re - α.im * -α.im = 1
    nlinarith⟩

private theorem cayley_rotation_formula (α : ℂ) (hα : ‖α‖ = 1) (z : ℍ) :
    cayley (rotationMatrix α hα • z : ℍ) = α ^ 2 * cayley z := by
  let m := rotationMatrix α hα
  let a : ℂ := α.re
  let b : ℂ := α.im
  let N : ℂ := a * z + b
  let D : ℂ := -b * z + a
  have hcoe : (↑(m • z) : ℂ) = N / D := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [m, rotationMatrix, N, D, a, b]
  have hD : D ≠ 0 := by
    have he : (m 1 0 : ℂ) * z + (m 1 1 : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using
        UpperHalfPlane.denom_ne_zero (SpecialLinearGroup.mapGL ℝ m) z
    change ((↑(-α.im) : ℂ) * z + (α.re : ℂ)) ≠ 0 at he
    simpa [D, a, b] using he
  have hα₁ : a + b * I = α := Complex.re_add_im α
  have hα₂ : a - b * I = starRingEnd ℂ α := by
    apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im]
  have hN₁ : N - I * D = α * ((z : ℂ) - I) := by
    rw [← hα₁]
    dsimp [N, D]
    linear_combination b * Complex.I_mul_I
  have hN₂ : N + I * D = starRingEnd ℂ α * ((z : ℂ) + I) := by
    rw [← hα₂]
    dsimp [N, D]
    linear_combination b * Complex.I_mul_I
  have hα₃ : α * starRingEnd ℂ α = 1 := by simp [Complex.mul_conj', hα]
  have hconj : starRingEnd ℂ α ≠ 0 := by
    intro he
    simp [he] at hα₃
  have hz := add_I_ne_zero z.im_pos
  have hplus : N / D + I ≠ 0 := hcoe ▸ add_I_ne_zero (m • z).im_pos
  have hpos : N + I * D ≠ 0 := hN₂ ▸ mul_ne_zero hconj hz
  calc
    cayley (m • z : ℍ) = (N / D - I) / (N / D + I) := by rw [cayley, hcoe]
    _ = (N - I * D) / (N + I * D) := by field_simp <;> ring
    _ = (α / starRingEnd ℂ α) * cayley z := by
      rw [hN₁, hN₂, cayley, div_mul_div_comm]
    _ = _ := by
      congr 1
      apply (div_eq_iff hconj).mpr
      linear_combination -α * hα₃

private theorem cayley_rotation (α : ℂ) (hα : ‖α‖ = 1) :
    ∃ m : SL(2, ℝ), ∀ z : ℍ, cayley (m • z : ℍ) = α ^ 2 * cayley z :=
  ⟨rotationMatrix α hα, cayley_rotation_formula α hα⟩

private theorem normalized_eq_matrix {u v : ℍ → ℍ}
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u) (hv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω v)
    (hu₀ : u UpperHalfPlane.I = UpperHalfPlane.I) (hv₀ : v UpperHalfPlane.I = UpperHalfPlane.I)
    (hinv : LeftInverse v u) :
    ∃ m : SL(2, ℝ), ∀ z : ℍ, u z = m • z := by
  obtain ⟨k, hk, h⟩ := diskMap_eq_mul hu hv hu₀ hv₀ hinv
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  have hn : ‖α‖ ^ 2 = 1 := by rw [← norm_pow, hα, hk]
  have hα' : ‖α‖ = 1 := by
    exact (sq_eq_sq₀ (norm_nonneg α) zero_le_one).mp (hn.trans (one_pow 2).symm)
  obtain ⟨m, hm⟩ := cayley_rotation α hα'
  refine ⟨m, fun z => ?_⟩
  have he : cayley (u z) = cayley (m • z : ℍ) := by
    rw [← diskMap_cayley u z, hm, hα, h _ (cayley_norm_lt_one z.im_pos)]
  apply UpperHalfPlane.ext
  simpa only [uncayley_cayley (u z).im_pos, uncayley_cayley (m • z).im_pos] using
    congrArg uncayley he

private theorem holomorphic_eq_matrix {u v : ℍ → ℍ}
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u) (hv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω v)
    (hinv : LeftInverse v u) : ∃ m : SL(2, ℝ), ∀ z : ℍ, u z = m • z := by
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I (u UpperHalfPlane.I)
  have hsmul (g : SL(2, ℝ)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => g • z) :=
    UpperHalfPlane.contMDiff_smul (g := SpecialLinearGroup.mapGL ℝ g) (by simp)
  let u' : ℍ → ℍ := fun z => m⁻¹ • u z
  let v' : ℍ → ℍ := fun z => v (m • z)
  have hu' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω u' := (hsmul m⁻¹).comp hu
  have hv' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω v' := hv.comp (hsmul m)
  have hu₀ : u' UpperHalfPlane.I = UpperHalfPlane.I := by
    change m⁻¹ • u UpperHalfPlane.I = UpperHalfPlane.I
    rw [← hm, inv_smul_smul]
  have hv₀ : v' UpperHalfPlane.I = UpperHalfPlane.I := by
    change v (m • UpperHalfPlane.I) = UpperHalfPlane.I
    rw [hm, hinv]
  have he : LeftInverse v' u' := by
    intro z
    change v (m • (m⁻¹ • u z)) = z
    rw [smul_inv_smul, hinv]
  obtain ⟨b, hb⟩ := normalized_eq_matrix hu' hv' hu₀ hv₀ he
  refine ⟨m * b, fun z => ?_⟩
  rw [mul_smul, ← hb]
  exact (smul_inv_smul m (u z)).symm

private theorem lift_conjugacy (Γ : TriangleRealization)
    {K L : Subgroup PSL(2, ℝ)} (hK : K ≤ Γ.embedding.range)
    (hL : L ≤ Γ.embedding.range) (hfK : ActsFreely K) (hfL : ActsFreely L)
    (e : Biholomorphism K L) :
    ∃ g : PSL(2, ℝ), K.map (MulAut.conj g) = L := by
  obtain ⟨u, v, hlu, hru, hdu, hdv, hu, hv⟩ := lift_equiv (covering Γ hK hfK) (covering Γ hL hfL) e
  obtain ⟨m, hm⟩ := holomorphic_eq_matrix hdu hdv hlu
  let g := pslQuotient m
  have hgu (z : ℍ) : u z = g • z := hm z
  have hgv (z : ℍ) : v z = g⁻¹ • z := by
    calc
      v z = g⁻¹ • (g • v z) := (inv_smul_smul g _).symm
      _ = g⁻¹ • z := by rw [← hgu, hru]
  refine ⟨g, le_antisymm (conjugate_le (covering Γ hL hfL) u hu g hgu) ?_⟩
  have hback := conjugate_le (covering Γ hK hfK) v hv g⁻¹ hgv
  intro b hb
  refine ⟨(MulAut.conj g⁻¹) b, hback ⟨b, hb, rfl⟩, ?_⟩
  simp [MulAut.conj_apply, ← mul_assoc]

private theorem triangleFG : Group.FG TriangleGroup := by
  rw [Group.fg_iff]
  exact ⟨Set.range (PresentedGroup.of : Bool → TriangleGroup), PresentedGroup.closure_range_of _,
    Set.finite_range _⟩

private theorem coarse_orbit (Γ : TriangleRealization) :
    ∃ R : ℝ, ∀ z : ℍ, ∃ g : TriangleGroup, dist (Γ.embedding g • UpperHalfPlane.I) z ≤ R := by
  classical
  letI := continuousSMulPSL
  letI := isometricSMulPSL
  letI := Γ.cocompact
  let pr := project Γ.embedding.range
  let U : ℕ → Set (OrbitQuotient Γ.embedding.range) :=
    fun n => Set.image pr (Metric.ball UpperHalfPlane.I n)
  have hop : ∀ n, IsOpen (U n) := fun n =>
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ Metric.isOpen_ball
  have hcov : (Set.univ : Set (OrbitQuotient Γ.embedding.range)) ⊆ ⋃ n, U n := by
    intro q _
    obtain ⟨z, rfl⟩ := surjective_project Γ.embedding.range q
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
    exact Set.mem_iUnion.mpr ⟨n, z, hn, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hop hcov
  let R : ℕ := t.sup id
  refine ⟨(R : ℝ), fun z => ?_⟩
  obtain ⟨n, hn, w, hw, hproj⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (pr z)))
  obtain ⟨g, hg⟩ := project_eq hproj.symm
  obtain ⟨x, hx⟩ := g.property
  refine ⟨x, ?_⟩
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
  calc
    dist (Γ.embedding x • UpperHalfPlane.I) z
      = dist ((g : PSL(2, ℝ)) • UpperHalfPlane.I) (g • w) := by rw [hx, hg]
    _ = dist UpperHalfPlane.I w := dist_smul (g : PSL(2, ℝ)) _ _
    _ ≤ _ := (by simpa [dist_comm] using hw.le : dist UpperHalfPlane.I w ≤ (n : ℝ)).trans
      (by exact_mod_cast hle)

private theorem coarse_finiteIndex_orbit (Γ : TriangleRealization) (K : Subgroup TriangleGroup)
    [K.Normal] [K.FiniteIndex] :
    ∃ R : ℝ, ∀ z : ℍ, ∃ k : K, dist (Γ.embedding k • UpperHalfPlane.I) z ≤ R := by
  classical
  letI := isometricSMulPSL
  letI := Fintype.ofFinite (TriangleGroup ⧸ K)
  let mk := QuotientGroup.mk' K
  let rep : (TriangleGroup ⧸ K) → TriangleGroup := Quotient.out
  let d : (TriangleGroup ⧸ K) → ℝ := fun q => dist UpperHalfPlane.I (Γ.embedding (rep q) • UpperHalfPlane.I)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  obtain ⟨R, hR⟩ := coarse_orbit Γ
  refine ⟨C + R, fun z => ?_⟩
  obtain ⟨g, hg⟩ := hR z
  let a := rep (mk g)
  have ha : mk a = mk g := Quotient.out_eq _
  have hk : g * a⁻¹ ∈ K := by
    rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, ha, mul_inv_cancel]
  let k : K := ⟨g * a⁻¹, hk⟩
  have hka : (k : TriangleGroup) * a = g := inv_mul_cancel_right g a
  refine ⟨k, (dist_triangle (Γ.embedding k • UpperHalfPlane.I)
    (Γ.embedding g • UpperHalfPlane.I) z).trans (add_le_add ?_ hg)⟩
  have he : Γ.embedding g • UpperHalfPlane.I =
      Γ.embedding k • (Γ.embedding a • UpperHalfPlane.I) := by
    rw [← mul_smul, ← map_mul, hka]
  rw [he, dist_smul]
  exact Finset.le_sup' d (Finset.mem_univ (mk g))

private theorem uniformly_small_displacement {g : PSL(2, ℝ)} {R : ℝ}
    (h : ∀ z : ℍ, dist (g • z) z ≤ R) : g = 1 := by
  obtain ⟨m, rfl⟩ := (show Surjective pslQuotient from QuotientGroup.mk_surjective) g
  let N : ℂ → ℂ := fun z => (m 0 0 : ℂ) * z + (m 0 1 : ℂ)
  let D : ℂ → ℂ := fun z => (m 1 0 : ℂ) * z + (m 1 1 : ℂ)
  have root (x : ℝ) : N x - x * D x = 0 := by
    let t : ℕ → ℝ := fun n => 1 / (↑n + 1)
    have htp (n : ℕ) : 0 < t n := by dsimp [t]; positivity
    let z : ℕ → ℍ := fun n => ⟨(x : ℂ) + (t n : ℂ) * Complex.I, by
      simpa [Complex.mul_im] using htp n⟩
    have hz (n : ℕ) : (z n).im = t n := by simp [z, Complex.mul_im]
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => (z n : ℂ)) atTop (𝓝 (x : ℂ)) := by
      have ht' := (Complex.continuous_ofReal.tendsto 0).comp ht
      simpa [z, Function.comp_def] using tendsto_const_nhds.add (ht'.mul_const Complex.I)
    have hN : Continuous N := by dsimp [N]; fun_prop
    have hD : Continuous D := by dsimp [D]; fun_prop
    have hDlim := (hD.tendsto (x : ℂ)).comp hlim
    have hlim' : Tendsto (fun n => ‖N (z n) - (z n : ℂ) * D (z n)‖) atTop
        (𝓝 ‖N x - x * D x‖) :=
      (((hN.tendsto (x : ℂ)).comp hlim).sub (hlim.mul hDlim)).norm
    have hlim₀ : Tendsto (fun n => t n * (Real.exp R - 1) * ‖D (z n)‖)
        atTop (𝓝 0) := by simpa using (ht.mul_const (Real.exp R - 1)).mul hDlim.norm
    have hn (n : ℕ) :
        ‖N (z n) - (z n : ℂ) * D (z n)‖ ≤ t n * (Real.exp R - 1) * ‖D (z n)‖ := by
      have hc : (↑(m • z n) : ℂ) = N (z n) / D (z n) := by
        simp [N, D, UpperHalfPlane.coe_specialLinearGroup_apply]
      have hd : D (z n) ≠ 0 := by
        simpa [D, UpperHalfPlane.denom] using
          UpperHalfPlane.denom_ne_zero (SpecialLinearGroup.mapGL ℝ m) (z n)
      have hm : (↑(m • z n) : ℂ) * D (z n) = N (z n) := ((div_eq_iff hd).mp hc.symm).symm
      have e := (UpperHalfPlane.dist_coe_le (m • z n) (z n)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr (h (z n))) 1)
          (z n).im_pos.le)
      rw [dist_eq_norm, hz] at e
      rw [← hm, ← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hlim' hlim₀ hn)
  have h₀ := congrArg Complex.re (root 0)
  have h₁ := congrArg Complex.re (root 1)
  have h₂ := congrArg Complex.re (root (-1))
  simp [N, D, Complex.mul_re] at h₀ h₁ h₂
  have h₃ : m 1 0 = 0 := by linarith
  have h₄ : m 1 1 = m 0 0 := by linarith
  have hm : m ∈ Subgroup.center SL(2, ℝ) := by
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    have hdet := m.property
    rw [Matrix.det_fin_two] at hdet
    refine ⟨m 0 0, ?_, ?_⟩
    · simp [h₀, h₃, h₄, pow_two] at hdet ⊢
      exact hdet
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h₀, h₃, h₄]
  exact (QuotientGroup.eq_one_iff m).mpr hm

private theorem finiteIndex_centralizer_trivial (Γ : TriangleRealization)
    (K : Subgroup TriangleGroup) [K.Normal] [K.FiniteIndex] {g : PSL(2, ℝ)}
    (hg : ∀ k : K, Commute g (Γ.embedding k)) : g = 1 := by
  letI := isometricSMulPSL
  obtain ⟨R, hR⟩ := coarse_finiteIndex_orbit Γ K
  let i := UpperHalfPlane.I
  apply uniformly_small_displacement (R := R + dist (g • i) i + R)
  intro z
  obtain ⟨k, hk⟩ := hR z
  let w : ℍ := Γ.embedding k • i
  have he : dist (g • w) w = dist (g • i) i := by
    dsimp [w]
    rw [← mul_smul, (hg k).eq, mul_smul, dist_smul]
  calc
    dist (g • z) z ≤ dist (g • z) (g • w) + dist (g • w) z := dist_triangle _ _ _
    _ ≤ dist (g • z) (g • w) + (dist (g • w) w + dist w z) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ ≤ R + dist (g • i) i + R := by
      rw [dist_smul, he, dist_comm z w]
      linarith

private theorem discrete_normalizer (Γ : TriangleRealization)
    {K : Subgroup TriangleGroup} [K.Normal] [K.FiniteIndex] :
    DiscreteTopology (Subgroup.normalizer (K.map Γ.embedding : Set PSL(2, ℝ))) := by
  classical
  letI := Γ.discrete
  letI := triangleFG
  let S := K.map Γ.embedding
  let D := Subgroup.normalizer (S : Set PSL(2, ℝ))
  obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff K).mp
    ((Group.fg_iff_subgroup_fg K).mp inferInstance)
  obtain ⟨t, ht⟩ : S.FG := (Subgroup.fg_iff S).mpr
    ⟨Set.image Γ.embedding T, by rw [← MonoidHom.map_closure, hT], hTf.image _⟩
  have hmem : (t : Set PSL(2, ℝ)) ⊆ S := ht ▸ Subgroup.subset_closure
  letI := subgroupDiscrete (Subgroup.map_le_range Γ.embedding K)
  let c (s : t) (g : D) : S :=
    ⟨(g : PSL(2, ℝ)) * s * (g : PSL(2, ℝ))⁻¹,
      (Subgroup.mem_normalizer_iff.mp g.property _).mp (hmem s.property)⟩
  have hc (s : t) : Continuous (c s) := by
    apply Continuous.subtype_mk
    change Continuous (fun g : D => (g : PSL(2, ℝ)) * (s : PSL(2, ℝ)) * (g : PSL(2, ℝ))⁻¹)
    fun_prop
  let U (s : t) : Set D := c s ⁻¹' {⟨s, hmem s.property⟩}
  have hU : IsOpen (⋂ s : t, U s) :=
    isOpen_iInter_of_finite fun s => (isOpen_discrete _).preimage (hc s)
  apply discreteTopology_of_isOpen_singleton_one
  convert hU using 1
  ext g
  simp only [Set.mem_singleton_iff, Set.mem_iInter, U, Set.mem_preimage, Subtype.ext_iff]
  constructor
  · intro hg s
    simp [hg, c]
  · intro hg
    have hclosure : S ≤ Subgroup.centralizer ({(g : PSL(2, ℝ))} : Set PSL(2, ℝ)) := by
      rw [← ht]
      rw [Subgroup.closure_le]
      intro a ha
      change a ∈ Subgroup.centralizer ({(g : PSL(2, ℝ))} : Set PSL(2, ℝ))
      rw [Subgroup.mem_centralizer_singleton_iff]
      have he := hg ⟨a, ha⟩
      change (g : PSL(2, ℝ)) * a * (g : PSL(2, ℝ))⁻¹ = a at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    apply finiteIndex_centralizer_trivial Γ K
    intro k
    have hk := hclosure (Subgroup.mem_map_of_mem Γ.embedding k.property)
    exact (Subgroup.mem_centralizer_singleton_iff.mp hk).symm

private theorem orbit_sublevel_finite (D : Subgroup PSL(2, ℝ)) [DiscreteTopology D]
    (p z : ℍ) (R : ℝ) : {d : D | dist (d • p) z ≤ R}.Finite := by
  letI := center_isClosed
  letI := isometricSMulPSL
  have hcl : IsClosed (D : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discrete
  have hp : IsProperMap (fun d : D => (d : PSL(2, ℝ)) • UpperHalfPlane.I) :=
    isProperMapPSLSmulI.comp hcl.isClosedEmbedding_subtypeVal.isProperMap
  let B := Metric.closedBall UpperHalfPlane.I (dist UpperHalfPlane.I p + R + dist z UpperHalfPlane.I)
  apply (hp.isCompact_preimage (isCompact_closedBall _ _) : IsCompact (_ ⁻¹' B)).finite_of_discrete.subset
  intro d hd
  change dist ((d : PSL(2, ℝ)) • p) z ≤ R at hd
  change dist ((d : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ _
  calc
    _ ≤ dist ((d : PSL(2, ℝ)) • UpperHalfPlane.I) ((d : PSL(2, ℝ)) • p) +
        dist ((d : PSL(2, ℝ)) • p) UpperHalfPlane.I := dist_triangle _ _ _
    _ ≤ dist UpperHalfPlane.I p + (R + dist z UpperHalfPlane.I) := by
      rw [dist_smul]
      have he : dist ((d : PSL(2, ℝ)) • p) UpperHalfPlane.I ≤ R + dist z UpperHalfPlane.I :=
        (dist_triangle ((d : PSL(2, ℝ)) • p) z UpperHalfPlane.I).trans
          (add_le_add_left hd (dist z UpperHalfPlane.I))
      exact add_le_add_right he (dist UpperHalfPlane.I p)
    _ = _ := (add_assoc _ _ _).symm

private theorem exists_orbit_minimizer (D : Subgroup PSL(2, ℝ)) [DiscreteTopology D]
    (p z : ℍ) : ∃ d : D, ∀ g : D, dist (d • p) z ≤ dist (g • p) z := by
  let S : Set D := {d | dist (d • p) z ≤ dist p z}
  have hS : S.Finite := orbit_sublevel_finite D p z _
  obtain ⟨d, hd, hm⟩ := S.exists_min_image (fun g => dist (g • p) z) hS
    ⟨1, by simp [S]⟩
  refine ⟨d, fun g => ?_⟩
  by_cases hg : g ∈ S
  · exact hm g hg
  · exact le_trans hd (lt_of_not_ge hg).le

private theorem fixed_subsingleton {g : PSL(2, ℝ)} (hg : g ≠ 1) :
    {z : ℍ | g • z = z}.Subsingleton := by
  letI := faithfulSMulPSL
  obtain ⟨m, rfl⟩ := (show Surjective pslQuotient from QuotientGroup.mk_surjective) g
  let a : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ m
  have ha : a ∉ Subgroup.center _ := by
    intro hc
    apply hg
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ℍ)
    intro z
    change a • z = 1 • z
    rw [one_smul]
    exact UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mpr hc z
  have hpos : 0 < a.val.det := by simp [a]
  intro p hp q hq
  change a • p = p at hp
  change a • q = q at hq
  have hell := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hpos ha ⟨p, hp⟩
  exact ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp hp).trans
    ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp hq).symm

private noncomputable def radialCosh (z : ℍ) : ℝ := Real.cosh (dist z UpperHalfPlane.I)

-- Spatial coordinates in the hyperboloid model with center i.
private noncomputable def planeVec (z : ℍ) : ℂ :=
  ⟨(z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im), - z.re / z.im⟩

private theorem radialCosh_eq (z : ℍ) :
    radialCosh z = (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := by
  simp [radialCosh, UpperHalfPlane.cosh_dist']

private theorem radialCosh_one_lt {z : ℍ} (hz : z ≠ UpperHalfPlane.I) : 1 < radialCosh z := by
  simpa [radialCosh] using
    (Real.cosh_lt_cosh.mpr (by simpa [abs_of_nonneg (dist_nonneg (x := z))]
      using (dist_pos.mpr hz)) : Real.cosh 0 < Real.cosh (dist z UpperHalfPlane.I))

private theorem radialCosh_le_iff {z w : ℍ} : radialCosh z ≤ radialCosh w ↔
    dist z UpperHalfPlane.I ≤ dist w UpperHalfPlane.I := by
  simp [radialCosh, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]

private theorem radialCosh_I : radialCosh UpperHalfPlane.I = 1 := by simp [radialCosh]

private theorem planeVec_sq (z : ℍ) : ‖planeVec z‖ ^ 2 = radialCosh z ^ 2 - 1 := by
  rw [← Complex.normSq_eq_norm_sq, radialCosh_eq]
  simp only [Complex.normSq_apply, planeVec]
  field_simp [z.im_ne_zero]
  ring

private theorem cosh_dist_planeVec (z w : ℍ) :
    Real.cosh (dist z w) = radialCosh z * radialCosh w -
      (planeVec z * starRingEnd ℂ (planeVec w)).re := by
  rw [UpperHalfPlane.cosh_dist', radialCosh_eq, radialCosh_eq]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, planeVec]
  field_simp [z.im_ne_zero, w.im_ne_zero]
  ring

private theorem planeVec_eq_cayley (z : ℍ) :
    planeVec z = (↑(radialCosh z + 1) : ℂ) * cayley z := by
  rw [cayley, ← mul_div_assoc, eq_div_iff (add_I_ne_zero z.im_pos), radialCosh_eq]
  apply Complex.ext
  · simp only [planeVec, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.add_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [z.im_ne_zero]
    ring
  · simp only [planeVec, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.add_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [z.im_ne_zero]
    ring

private theorem radialCosh_smul_fix {g : PSL(2, ℝ)} (hg : g • UpperHalfPlane.I = UpperHalfPlane.I)
    (z : ℍ) : radialCosh (g • z) = radialCosh z := by
  letI := isometricSMulPSL
  exact congrArg Real.cosh (by
    calc
      dist (g • z) UpperHalfPlane.I = dist (g • z) (g • UpperHalfPlane.I) := by rw [hg]
      _ = _ := dist_smul _ _ _)

private theorem planeVec_smul_fix {g : PSL(2, ℝ)} {α : ℂ}
    (hg : g • UpperHalfPlane.I = UpperHalfPlane.I)
    (hrot : ∀ z : ℍ, cayley (g • z : ℍ) = α * cayley z) (z : ℍ) :
    planeVec (g • z) = α * planeVec z := by
  rw [planeVec_eq_cayley, planeVec_eq_cayley, radialCosh_smul_fix hg, hrot]
  ring

private theorem rotation_displacement {g : PSL(2, ℝ)} {α : ℂ}
    (hg : g • UpperHalfPlane.I = UpperHalfPlane.I)
    (hrot : ∀ z : ℍ, cayley (g • z : ℍ) = α * cayley z) (z : ℍ) :
    Real.cosh (dist (g • z) z) = 1 + (1 - α.re) * (radialCosh z ^ 2 - 1) := by
  rw [cosh_dist_planeVec, radialCosh_smul_fix hg, planeVec_smul_fix hg hrot, mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, planeVec_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private theorem sl_cayley_hamilton (m : SL(2, ℝ)) :
    (m.val)^2 = m.val.trace • m.val - 1 := by
  have hd := m.property
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    nlinarith

-- Advance the coefficients of a matrix power in the span of the matrix and the identity.
private theorem sl_trace_power (m : SL(2, ℝ)) {n : ℕ} {a b : ℝ}
    (h : m.val ^ n = a • m.val + b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    m.val ^ (n+1) = (a*m.val.trace+b) • m.val + (-a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_succ, h, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two,
    sl_cayley_hamilton, smul_sub, smul_smul]
  module

private theorem sl_pow_linear (m : SL(2, ℝ)) :
    let t := m.val.trace
    m.val ^ 2 = t • m.val + (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    m.val ^ 3 = (t^2-1) • m.val + (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    m.val ^ 7 = (t^6-5*t^4+6*t^2-1) • m.val +
      (-t^5+4*t^3-3*t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let t := m.val.trace
  change _ ∧ _ ∧ _
  have h₂ : m.val ^ 2 = t • m.val + (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [t, sub_eq_add_neg] using sl_cayley_hamilton m
  have h₃ : m.val ^ 3 = (t^2-1) • m.val + (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    convert sl_trace_power m h₂ using 2 <;> dsimp [t] <;> first | ring | congr 1 <;> ring
  have h₄ := sl_trace_power m h₃
  have h₅ := sl_trace_power m h₄
  have h₆ := sl_trace_power m h₅
  have h₇ := sl_trace_power m h₆
  refine ⟨h₂, h₃, ?_⟩
  convert h₇ using 2 <;> dsimp [t] <;> first | ring | congr 1 <;> ring

private theorem sl_trace_coeff_eq_zero {m : SL(2, ℝ)} (hm : pslQuotient m ≠ 1)
    {n : ℕ} (hn : pslQuotient m ^ n = 1) {a b : ℝ}
    (h : m.val ^ n = a • m.val + b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    a = 0 := by
  have hc : m ^ n ∈ Subgroup.center SL(2, ℝ) :=
    (QuotientGroup.eq_one_iff _).mp (show pslQuotient (m ^ n) = 1 by rwa [map_pow])
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr' : Matrix.scalar (Fin 2) r = m.val ^ n := by
    exact hr.trans (Matrix.SpecialLinearGroup.coe_pow m n)
  rw [h] at hr'
  by_contra ha
  apply hm
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hr'
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hr'
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hr'
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hr'
  simp [Matrix.scalar_apply] at h01 h10 h00 h11
  have e01 : m 0 1 = 0 := by simpa [ha] using h01.symm
  have e10 : m 1 0 = 0 := by simpa [ha] using h10.symm
  have ed : m 0 0 = m 1 1 := by
    apply mul_left_cancel₀ ha
    linarith
  refine ⟨m 0 0, ?_, ?_⟩
  · have hd := m.property
    rw [Matrix.det_fin_two, ← ed, e01, e10] at hd
    simpa [pow_two] using hd
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, e01, e10, ed]

private theorem sl_trace_zero_of_order_two {m : SL(2, ℝ)} (hm : pslQuotient m ≠ 1)
    (h : pslQuotient m ^ 2 = 1) : m.val.trace = 0 :=
  sl_trace_coeff_eq_zero hm h (sl_pow_linear m).1

private theorem sl_trace_sq_of_order_three {m : SL(2, ℝ)} (hm : pslQuotient m ≠ 1)
    (h : pslQuotient m ^ 3 = 1) : m.val.trace ^ 2 = 1 := by
  have e := sl_trace_coeff_eq_zero hm h (sl_pow_linear m).2.1
  linarith

private theorem fixed_of_order_seven {m : SL(2, ℝ)} (hm : pslQuotient m ≠ 1)
    (h : pslQuotient m ^ 7 = 1) : ∃ p : ℍ, pslQuotient m • p = p := by
  have e := sl_trace_coeff_eq_zero hm h (sl_pow_linear m).2.2
  let t := m.val.trace
  change t^6 - 5*t^4 + 6*t^2 - 1 = 0 at e
  have htr : t^2 < 4 := by
    by_contra! hn
    have hid : t^6 - 5*t^4 + 6*t^2 - 1 =
        (t^2 - 4)^3 + 7*(t^2 - 4)^2 + 14*(t^2 - 4) + 7 := by ring
    rw [e] at hid
    have : 0 ≤ t^2 - 4 := sub_nonneg.mpr hn
    linarith [pow_nonneg this 3, sq_nonneg (t^2 - 4)]
  let g : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ m
  have hg : 0 < g.val.det := by simp [g]
  have hell : g.IsElliptic := by
    change g.val.discr < 0
    rw [Matrix.discr_fin_two]
    change t^2 - 4 * m.val.det < 0
    rw [m.property]
    linarith
  exact ⟨UpperHalfPlane.fixedPt g hell,
    (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl⟩

private theorem sl_fix_I_entries {m : SL(2, ℝ)} (hm : pslQuotient m • UpperHalfPlane.I = UpperHalfPlane.I) :
    m 0 0 = m 1 1 ∧ m 0 1 = -m 1 0 := by
  exact (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos
    (g := SpecialLinearGroup.mapGL ℝ m) (by simp)).mp hm

private theorem rotation_of_fixed {m : SL(2, ℝ)}
    (hm : pslQuotient m • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ (α : ℂ) (hα : ‖α‖ = 1), m = rotationMatrix α hα := by
  obtain ⟨ha, hb⟩ := sl_fix_I_entries hm
  let α : ℂ := ⟨m 0 0, m 0 1⟩
  have hd := m.property
  rw [Matrix.det_fin_two, ← ha] at hd
  have hb' : m 1 0 = -m 0 1 := by linarith
  rw [hb'] at hd
  have hs : ‖α‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, α]
    linarith
  have hα : ‖α‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hs.trans (one_pow 2).symm)
  refine ⟨α, hα, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix, α, ← ha, hb']

private theorem sl_action_height (m : SL(2, ℝ)) :
    radialCosh (m • UpperHalfPlane.I) =
      (m 0 0 ^ 2 + m 0 1 ^ 2 + m 1 0 ^ 2 + m 1 1 ^ 2) / 2 := by
  let z := m • UpperHalfPlane.I
  let d := m 1 0 ^ 2 + m 1 1 ^ 2
  let n := m 0 0 ^ 2 + m 0 1 ^ 2
  have hd : 0 < d := by
    have hp := UpperHalfPlane.normSq_denom_pos (SpecialLinearGroup.mapGL ℝ m)
      (z := (UpperHalfPlane.I : ℂ)) UpperHalfPlane.I.im_ne_zero
    simpa [d, UpperHalfPlane.denom, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      pow_two, add_comm] using hp
  have hzi : z.im = 1 / d := by
    change ((SpecialLinearGroup.mapGL ℝ m) • UpperHalfPlane.I).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    simp [d, UpperHalfPlane.denom, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      pow_two, add_comm]
  have hzn : Complex.normSq z = n / d := by
    simp [z, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.normSq_div, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, d, n, pow_two, add_comm]
  change radialCosh z = _
  rw [radialCosh_eq]
  have he : z.re ^ 2 + z.im ^ 2 = n / d := by
    simpa [Complex.normSq_apply, pow_two] using hzn
  rw [he, hzi]
  field_simp [hd.ne']
  dsimp [n, d]
  ring

private theorem trace_rotation_displacement (m : SL(2, ℝ)) (htr : m.val.trace = 0)
    (α : ℂ) (hα : ‖α‖ = 1) (htr' : ((m * rotationMatrix α hα).val.trace)^2 = 1) :
    (1 - (α^2).re) * (radialCosh (m • UpperHalfPlane.I) + 1) = 1 := by
  have hn : α.re ^ 2 + α.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, hα, pow_two] using Complex.normSq_eq_norm_sq α
  have hd := m.property
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.trace_fin_two] at htr
  have he : m 1 1 = -m 0 0 := by linarith
  rw [he] at hd
  have hf : ((m * rotationMatrix α hα).val.trace) =
      α.im * (m 1 0 - m 0 1) := by
    change (m.val * (rotationMatrix α hα).val).trace = _
    simp [Matrix.trace_fin_two, rotationMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, he]
    ring
  rw [hf] at htr'
  rw [sl_action_height, he]
  simp only [pow_two, Complex.mul_re]
  have hi : m 0 0 ^ 2 + m 0 1 * m 1 0 = -1 := by nlinarith
  have hj : (1 - (α.re * α.re - α.im * α.im)) = 2 * α.im^2 := by nlinarith
  rw [hj]
  linear_combination htr' + 2 * α.im^2 * hi

private theorem planeVec_zpow {g : PSL(2, ℝ)} {β : ℂ} (hb : β ≠ 0)
    (hrot : ∀ z : ℍ, planeVec (g • z) = β * planeVec z) (k : ℤ) (z : ℍ) :
    planeVec (g ^ k • z) = β ^ k * planeVec z := by
  have hi (w : ℍ) : planeVec (g⁻¹ • w) = β⁻¹ * planeVec w := by
    have e := hrot (g⁻¹ • w)
    rw [smul_inv_smul] at e
    rw [e, inv_mul_cancel_left₀ hb]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + n by ring, _root_.zpow_add, zpow_one, mul_smul, hrot, ih,
        zpow_add₀ hb, zpow_one, mul_assoc]
  | pred n ih =>
      have e : (-(n : ℤ) - 1) = -1 + -(n : ℤ) := by ring
      rw [e, _root_.zpow_add, _root_.zpow_neg_one, mul_smul, hi, ih, zpow_add₀ hb, _root_.zpow_neg_one, mul_assoc]

private theorem rotation_arg_seven (β : ℂ) (hb : ‖β‖ = 1) (hne : β ≠ 1)
    (hpow : β^7 = 1) (hre : 1/2 < β.re) :
    |β.arg| = 2 * Real.pi / 7 := by
  have hp : β = Complex.exp ((β.arg : ℂ) * Complex.I) := by
    simpa [hb] using (Complex.norm_mul_exp_arg_mul_I β).symm
  have hs : Complex.exp (7 * ((β.arg : ℂ) * Complex.I)) = 1 := by
    rw [show (7 : ℂ) = (↑(7 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, ← hp, hpow]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hs
  have hn' := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hn'
  have hbound : |β.arg| < Real.pi / 3 := by
    by_contra! h
    have e := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 3)
      (Complex.abs_arg_le_pi β) h
    have hcos := Complex.norm_mul_cos_arg β
    rw [hb, one_mul] at hcos
    rw [Real.cos_pi_div_three, Real.cos_abs, hcos] at e
    linarith
  have hnb : |(n : ℝ)| < 7 / 6 := by
    have eq : |(n : ℝ)| * (2 * Real.pi) = 7 * |β.arg| := by
      rw [← abs_of_pos (show 0 < 2 * Real.pi by positivity), ← abs_mul, ← hn', abs_mul]
      norm_num
    apply (lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2 * Real.pi))
    rw [eq]
    linarith
  have hnlo : (-2 : ℤ) < n := by
    have e := (abs_lt.mp hnb).1
    have : (-2 : ℝ) < n := by linarith
    exact_mod_cast this
  have hnhi : n < (2 : ℤ) := by
    have e := (abs_lt.mp hnb).2
    have : (n : ℝ) < 2 := by linarith
    exact_mod_cast this
  have hn0 : n ≠ 0 := by
    intro e
    subst n
    have he : β.arg = 0 := by push_cast at hn'; linarith
    apply hne
    calc
      β = Complex.exp ((β.arg : ℂ) * Complex.I) := hp
      _ = 1 := by simp [he]
  have hns : n = -1 ∨ n = 1 := by omega
  rcases hns with rfl | rfl
  · norm_num at hn'
    have harg : β.arg = -(2 * Real.pi / 7) := by linarith
    rw [harg, abs_neg, abs_of_pos (by positivity)]
  · norm_num at hn'
    have harg : β.arg = 2 * Real.pi / 7 := by linarith
    rw [harg, abs_of_pos (by positivity)]

private theorem rotation_align (β : ℂ) (hb : ‖β‖ = 1)
    (ha : |β.arg| = 2 * Real.pi / 7) (v : ℂ) :
    ∃ k : ℤ, ‖v‖ * Real.cos (Real.pi / 7) ≤ (β ^ k * v).re := by
  let t := β.arg
  have ht : t ≠ 0 := by
    intro e
    change |t| = _ at ha
    rw [e, abs_zero] at ha
    linarith [Real.pi_pos]
  let k : ℤ := -round (v.arg / t)
  have hround := abs_sub_round (v.arg / t)
  have hdiff : |v.arg + (k : ℝ) * t| ≤ Real.pi / 7 := by
    have he : v.arg + (k : ℝ) * t = (v.arg / t - (round (v.arg / t) : ℝ)) * t := by
      simp only [k, Int.cast_neg]
      field_simp
      ring
    rw [he, abs_mul, show |t| = _ from ha]
    linarith [mul_le_mul_of_nonneg_right hround (show 0 ≤ 2 * Real.pi / 7 by positivity)]
  have hp : β = Complex.exp ((t : ℂ) * Complex.I) := by
    simpa [hb, t] using (Complex.norm_mul_exp_arg_mul_I β).symm
  have he : β ^ k * v = (↑‖v‖ : ℂ) * Complex.exp
      ((↑(v.arg + (k : ℝ) * t) : ℂ) * Complex.I) := by
    conv_lhs => rw [hp, ← Complex.exp_int_mul, ← Complex.norm_mul_exp_arg_mul_I v]
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  refine ⟨k, ?_⟩
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Real.cos_abs (v.arg + (k : ℝ) * t)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hdiff

private theorem radialCosh_conj_rotation {g c : PSL(2, ℝ)} {β : ℂ}
    (hc : c • UpperHalfPlane.I = UpperHalfPlane.I)
    (hrot : ∀ z : ℍ, cayley (c • z : ℍ) = β * cayley z) :
    radialCosh ((g * c * g⁻¹) • UpperHalfPlane.I) =
      1 + (1 - β.re) * (radialCosh (g • UpperHalfPlane.I)^2 - 1) := by
  letI := isometricSMulPSL
  let i := UpperHalfPlane.I
  have hinv : radialCosh (g⁻¹ • i) = radialCosh (g • i) := by
    unfold radialCosh
    congr 1
    change dist (g⁻¹ • i) i = dist (g • i) i
    rw [← dist_smul g (g⁻¹ • i) i, smul_inv_smul, dist_comm]
  calc
    _ = Real.cosh (dist (c • (g⁻¹ • i)) (g⁻¹ • i)) := by
      unfold radialCosh
      congr 1
      change dist ((g * c * g⁻¹) • i) i = _
      rw [← dist_smul g (c • (g⁻¹ • i)) (g⁻¹ • i), smul_inv_smul, mul_assoc, mul_smul, mul_smul]
    _ = _ := by rw [rotation_displacement hc hrot, hinv]

private theorem square_sub_one_pos {x : ℝ} (hx : 1 < x) : 0 < x^2 - 1 := by
  nlinarith [sq_nonneg (x - 1)]

-- Conjugation by a shortest displacement below the threshold would produce a shorter one.
private theorem orbit_separation (D : Subgroup PSL(2, ℝ)) [DiscreteTopology D]
    {c : PSL(2, ℝ)} (hcD : c ∈ D) {β : ℂ} {L : ℝ}
    (hc : c • UpperHalfPlane.I = UpperHalfPlane.I)
    (hrot : ∀ z : ℍ, cayley (c • z : ℍ) = β * cayley z)
    (hL : 1 < L) (he : (1 - β.re) * (L + 1) = 1) :
    ∀ {g : PSL(2, ℝ)}, g ∈ D → g • UpperHalfPlane.I ≠ UpperHalfPlane.I →
      L ≤ radialCosh (g • UpperHalfPlane.I) := by
  intro g hg hgi
  by_contra! hgL
  let i := UpperHalfPlane.I
  let S : Set D := {d | 1 < radialCosh (d • i) ∧ radialCosh (d • i) ≤ radialCosh (g • i)}
  have hS : S.Finite := (orbit_sublevel_finite D i i (dist (g • i) i)).subset fun d hd =>
    radialCosh_le_iff.mp hd.2
  obtain ⟨d, hd, hmin⟩ := S.exists_min_image (fun d => radialCosh (d • i)) hS
    ⟨⟨g, hg⟩, radialCosh_one_lt hgi, le_rfl⟩
  let t : D := d * ⟨c, hcD⟩ * d⁻¹
  have hx : 1 < radialCosh (d • i) := hd.1
  have hy : radialCosh (d • i) < L := hd.2.trans_lt hgL
  have hs : 0 < 1 - β.re := pos_of_mul_pos_left (he ▸ zero_lt_one) (by linarith)
  have ht : radialCosh (t • i) = 1 + (1 - β.re) * (radialCosh (d • i)^2 - 1) :=
    radialCosh_conj_rotation hc hrot
  have ht₁ : 1 < radialCosh (t • i) := by
    rw [ht]
    have hxp := square_sub_one_pos hx
    linarith [mul_pos hs hxp]
  have ht₂ : radialCosh (t • i) < radialCosh (d • i) := by
    have hfactor : (1 - β.re) * (radialCosh (d • i) + 1) < 1 := by
      calc
        _ < (1 - β.re) * (L + 1) :=
          mul_lt_mul_of_pos_left (by linarith only [hy]) hs
        _ = 1 := he
    have e := mul_lt_mul_of_pos_right hfactor (show 0 < radialCosh (d • i) - 1 by linarith)
    rw [ht]
    linarith only [e, show (1 - β.re) * (radialCosh (d • i) ^ 2 - 1) =
      ((1 - β.re) * (radialCosh (d • i) + 1)) * (radialCosh (d • i) - 1) by ring]
  exact ht₂.not_ge (hmin t ⟨ht₁, ht₂.le.trans hd.2⟩)

-- The closest rotation direction makes an angle of at most π/7 with the point.
private theorem near_rotated_neighbor {c : PSL(2, ℝ)} {β : ℂ}
    (hc : c • UpperHalfPlane.I = UpperHalfPlane.I)
    (hrot : ∀ z : ℍ, cayley (c • z : ℍ) = β * cayley z)
    (hβ : ‖β‖ = 1) (harg : |β.arg| = 2 * Real.pi / 7)
    {q : ℍ} (hq : 1 < radialCosh q)
    (he : (1 - β.re) * (radialCosh q + 1) = 1)
    (z : ℍ) (hz : radialCosh q ≤ radialCosh z) :
    ∃ k : ℤ, dist (c ^ k • q) z < dist UpperHalfPlane.I z := by
  let a := radialCosh q
  let b := radialCosh z
  have ha : 1 < a := hq
  have hab : a ≤ b := hz
  have hb : 1 < b := ha.trans_le hab
  let W := ‖planeVec q‖ * ‖planeVec z‖
  have hW : W^2 = (a^2-1)*(b^2-1) := by dsimp [W, a, b]; rw [mul_pow, planeVec_sq, planeVec_sq]
  have hWpos : 0 < W := by
    have hh : 0 < W^2 := by
      rw [hW]
      exact mul_pos (square_sub_one_pos ha) (square_sub_one_pos hb)
    have hn : 0 ≤ W := by dsimp [W]; positivity
    exact hn.lt_of_ne (by intro h; rw [← h] at hh; norm_num at hh)
  have hcos : β.re < Real.cos (Real.pi / 7) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 7) (y := 2 * Real.pi / 7)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have e := Complex.norm_mul_cos_arg β
    rw [hβ, one_mul] at e
    rwa [← harg, Real.cos_abs, e] at h
  have hre : β.re * (a+1) = a := by
    change (1 - β.re) * (a+1) = 1 at he
    linear_combination -he
  have hsq : (b*(a^2-1))^2 ≤ (W*a)^2 := by
    rw [mul_pow W, hW]
    have hd : 0 ≤ (a^2-1)*(b^2-a^2) := by
      apply mul_nonneg
      · exact (square_sub_one_pos ha).le
      · exact sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hab 2)
    linarith only [hd, show (a^2-1)*(b^2-1)*a^2 - (b*(a^2-1))^2 =
      (a^2-1)*(b^2-a^2) by ring]
  have hbasic : b*(a^2-1) ≤ W*a :=
    (sq_le_sq₀ (mul_nonneg (by linarith) (square_sub_one_pos ha).le)
      (mul_nonneg hWpos.le (by linarith))).mp hsq
  have hdot : b * (a-1) < W * Real.cos (Real.pi / 7) := by
    apply (lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ a+1))
    calc
      b*(a-1)*(a+1) = b*(a^2-1) := by ring
      _ ≤ W*a := hbasic
      _ < W * Real.cos (Real.pi / 7) * (a+1) := by
        calc
          W*a = W*(β.re*(a+1)) := congrArg (W * ·) hre.symm
          _ < W*(Real.cos (Real.pi / 7)*(a+1)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hcos (by linarith)) hWpos
          _ = _ := (mul_assoc _ _ _).symm
  let v := planeVec q * starRingEnd ℂ (planeVec z)
  obtain ⟨k, hk⟩ := rotation_align β hβ harg v
  have hv : ‖v‖ = W := by simp [v, W]
  rw [hv] at hk
  have hnβ : β ≠ 0 := by intro h; simp [h] at hβ
  have hvec := planeVec_zpow hnβ (planeVec_smul_fix hc hrot) k q
  have hfix : c ^ k • UpperHalfPlane.I = UpperHalfPlane.I :=
    (MulAction.stabilizer PSL(2, ℝ) UpperHalfPlane.I).zpow_mem hc k
  have hlt : Real.cosh (dist (c ^ k • q) z) < Real.cosh (dist UpperHalfPlane.I z) := by
    rw [cosh_dist_planeVec, radialCosh_smul_fix hfix, hvec, mul_assoc, dist_comm UpperHalfPlane.I z]
    change a*b - (β ^ k * v).re < b
    linarith only [hdot, hk, show b*(a-1) = a*b-b by ring]
  exact ⟨k, by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_lt_cosh.mp hlt⟩

private theorem maximal_from_separated_orbit (H D : Subgroup PSL(2, ℝ))
    (hle : H ≤ D) [DiscreteTopology D] {a c : PSL(2, ℝ)}
    (ha : a ∈ H) (hcH : c ∈ H) {β : ℂ}
    (hc : c • UpperHalfPlane.I = UpperHalfPlane.I)
    (hrot : ∀ z : ℍ, cayley (c • z : ℍ) = β * cayley z)
    (hβ : ‖β‖ = 1) (harg : |β.arg| = 2 * Real.pi / 7)
    (hq : 1 < radialCosh (a • UpperHalfPlane.I))
    (he : (1 - β.re) * (radialCosh (a • UpperHalfPlane.I) + 1) = 1) :
    D = H := by
  letI := isometricSMulPSL
  letI := subgroupDiscrete hle
  let i := UpperHalfPlane.I
  let q := a • i
  have hsep {g : PSL(2, ℝ)} (hg : g ∈ D) (hn : g • i ≠ i) : radialCosh q ≤ radialCosh (g • i) :=
    orbit_separation D (hle hcH) hc hrot hq he hg hn
  have hnear := near_rotated_neighbor hc hrot hβ harg hq he
  apply le_antisymm _ hle
  intro g hg
  obtain ⟨h, hh⟩ := exists_orbit_minimizer H i (g • i)
  let t : PSL(2, ℝ) := (h : PSL(2, ℝ))⁻¹ * g
  have htD : t ∈ D := D.mul_mem (D.inv_mem (hle h.property)) hg
  have ht0 : t • i = i := by
    by_contra! hn
    obtain ⟨k, hk⟩ := hnear (t • i) (hsep htD hn)
    let j : H := h * ⟨c ^ k * a, H.mul_mem (H.zpow_mem hcH k) ha⟩
    have hm := hh j
    change dist ((h : PSL(2, ℝ)) • i) (g • i) ≤
      dist (((h : PSL(2, ℝ)) * (c ^ k * a)) • i) (g • i) at hm
    have htg : (h : PSL(2, ℝ)) • (t • i) = g • i := by simp [t, mul_smul]
    rw [← htg, mul_smul (h : PSL(2, ℝ)) (c ^ k * a), mul_smul (c ^ k) a,
      dist_smul, dist_smul] at hm
    exact hk.not_ge hm
  -- The remaining element fixes i. Compare its image of q with a rotated neighbor.
  have htz : radialCosh (t • q) = radialCosh q := radialCosh_smul_fix ht0 q
  obtain ⟨k, hk⟩ := hnear (t • q) htz.ge
  have hu : c ^ k • q = t • q := by
    by_contra! hne
    let s : PSL(2, ℝ) := (c ^ k * a)⁻¹ * (t * a)
    have hs : s ∈ D := D.mul_mem (D.inv_mem (D.mul_mem (D.zpow_mem (hle hcH) _) (hle ha)))
      (D.mul_mem htD (hle ha))
    have hsi : (c ^ k * a) • (s • i) = t • q := by
      rw [← mul_smul]
      simp [s, q, mul_smul]
    have hsq : (c ^ k * a) • i = c ^ k • q := by simp [q, mul_smul]
    have hsne : s • i ≠ i := by
      intro e
      rw [e, hsq] at hsi
      exact hne hsi
    have hm := radialCosh_le_iff.mp (hsep hs hsne)
    change dist q i ≤ dist (s • i) i at hm
    rw [← dist_smul (c ^ k * a) (s • i) i, hsi, hsq, dist_comm (t • q)] at hm
    have hq' : dist i (t • q) = dist q i := by
      calc
        dist i (t • q) = dist (t • i) (t • q) := congrArg (fun p => dist p (t • q)) ht0.symm
        _ = dist i q := dist_smul _ _ _
        _ = _ := dist_comm _ _
    exact hk.not_ge (hq'.trans_le hm)
  have htEq : t = c ^ k := by
    let s := (c ^ k)⁻¹ * t
    have hki : c ^ k • i = i := (MulAction.stabilizer PSL(2, ℝ) i).zpow_mem hc k
    have hsi : s • i = i := by
      change ((c ^ k)⁻¹ * t) • i = i
      rw [mul_smul, ht0]
      exact (congrArg (fun x : ℍ => (c ^ k)⁻¹ • x) hki).symm.trans (inv_smul_smul _ _)
    have hsq : s • q = q := by rw [show s = (c ^ k)⁻¹ * t from rfl, mul_smul, ← hu, inv_smul_smul]
    have hs : s = 1 := by
      by_contra hn
      have eq := fixed_subsingleton hn (show i ∈ {z : ℍ | s • z = z} from hsi)
        (show q ∈ {z : ℍ | s • z = z} from hsq)
      have : radialCosh q = 1 := by rw [← eq, radialCosh_I]
      exact hq.ne' this
    exact (inv_mul_eq_one.mp (show (c ^ k)⁻¹ * t = 1 from hs)).symm
  have hgt : g = (h : PSL(2, ℝ)) * t := by simp [t]
  rw [hgt, htEq]
  exact H.mul_mem h.property (H.zpow_mem hcH k)

private abbrev triRels : Set (FreeGroup Bool) :=
  {(FreeGroup.of false)^2, (FreeGroup.of true)^3, (FreeGroup.of false * FreeGroup.of true)^7}

private theorem triangle_relations (f : TriangleGroup →* PSL(2, ℝ)) :
    (f (PresentedGroup.of false))^2 = 1 ∧ (f (PresentedGroup.of true))^3 = 1 ∧
      (f (PresentedGroup.of false) * f (PresentedGroup.of true))^7 = 1 := by
  have h₂ := PresentedGroup.one_of_mem (rels := triRels)
    (show (FreeGroup.of false)^2 ∈ triRels by simp [triRels])
  have h₃ := PresentedGroup.one_of_mem (rels := triRels)
    (show (FreeGroup.of true)^3 ∈ triRels by simp [triRels])
  have h₇ := PresentedGroup.one_of_mem (rels := triRels)
    (show (FreeGroup.of false * FreeGroup.of true)^7 ∈ triRels by simp [triRels])
  have hr₂ : (PresentedGroup.of false : TriangleGroup)^2 = 1 := by
    simpa [PresentedGroup.of, map_pow] using h₂
  have hr₃ : (PresentedGroup.of true : TriangleGroup)^3 = 1 := by
    simpa [PresentedGroup.of, map_pow] using h₃
  have hr₇ : ((PresentedGroup.of false * PresentedGroup.of true) : TriangleGroup)^7 = 1 := by
    simpa [PresentedGroup.of, map_pow, map_mul] using h₇
  exact ⟨by rw [← map_pow, hr₂, map_one], by rw [← map_pow, hr₃, map_one],
    by rw [← map_mul, ← map_pow, hr₇, map_one]⟩

private theorem triangle_generators_not_both_fix (Γ : TriangleRealization) (p : ℍ) :
    ¬ (Γ.embedding (PresentedGroup.of false) • p = p ∧
       Γ.embedding (PresentedGroup.of true) • p = p) := by
  rintro ⟨hf, ht⟩
  letI := isometricSMulPSL
  let i := UpperHalfPlane.I
  have hfix (g : TriangleGroup) : Γ.embedding g • p = p :=
    PresentedGroup.generated_by triRels ((MulAction.stabilizer PSL(2, ℝ) p).comap Γ.embedding)
      (by intro b; cases b; exact hf; exact ht) g
  obtain ⟨R, hR⟩ := coarse_orbit Γ
  let B := 2 * dist i p + |R| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let z : ℍ := ⟨⟨0, Real.exp B⟩, Real.exp_pos _⟩
  have hz : B ≤ dist i z := by
    simpa [z, i, Real.dist_eq, abs_of_pos hB] using UpperHalfPlane.dist_log_im_le i z
  obtain ⟨g, hg⟩ := hR z
  have he : dist (Γ.embedding g • i) p = dist i p := by
    calc
      _ = dist (Γ.embedding g • i) (Γ.embedding g • p) := by rw [hfix]
      _ = _ := dist_smul _ _ _
  have e₁ := dist_triangle i (Γ.embedding g • i) z
  have e₂ := dist_triangle i p (Γ.embedding g • i)
  rw [dist_comm p, he] at e₂
  dsimp [B] at hz
  linarith [le_abs_self R]

private theorem eq_one_of_two_coprime_powers {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hm : g^m = 1) (hn : g^n = 1) (hc : m.Coprime n) : g = 1 := by
  have e := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [show m.gcd n = 1 from hc] at e
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp e)

private theorem triangle_elements_nontrivial (a b : PSL(2, ℝ)) (ha : a^2 = 1)
    (hb : b^3 = 1) (hc : (a*b)^7 = 1) (hn : ¬ (a = 1 ∧ b = 1)) :
    a ≠ 1 ∧ b ≠ 1 ∧ a*b ≠ 1 := by
  have ha' : a ≠ 1 := by
    intro e
    apply hn
    rw [e, one_mul] at hc
    exact ⟨e, eq_one_of_two_coprime_powers hb hc (by decide)⟩
  have hb' : b ≠ 1 := by
    intro e
    apply hn
    rw [e, mul_one] at hc
    exact ⟨eq_one_of_two_coprime_powers ha hc (by decide), e⟩
  refine ⟨ha', hb', ?_⟩
  intro e
  apply ha'
  rw [eq_inv_of_mul_eq_one_right e, inv_pow, inv_eq_one] at hb
  exact eq_one_of_two_coprime_powers ha hb (by decide)

private theorem discrete_conj (D : Subgroup PSL(2, ℝ)) [DiscreteTopology D] (u : PSL(2, ℝ)) :
    DiscreteTopology (D.map (MulAut.conj u).toMonoidHom) := by
  let e := MulAut.conj u
  let f (g : D.map e.toMonoidHom) : D := ⟨e.symm g, by
    obtain ⟨d, hd, he⟩ := g.property
    have h : e d = (g : PSL(2, ℝ)) := he
    rw [← h, e.symm_apply_apply]
    exact hd⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply Continuous.subtype_mk
    change Continuous (fun g : D.map e.toMonoidHom => e.symm g)
    change Continuous (fun g : D.map e.toMonoidHom => u⁻¹ * (g : PSL(2, ℝ)) * u)
    fun_prop
  · intro g h hh
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val hh)

private theorem maximal_triangle (Γ : TriangleRealization) (D : Subgroup PSL(2, ℝ))
    (hD : Γ.embedding.range ≤ D) (hd : DiscreteTopology D) :
    D = Γ.embedding.range := by
  letI := hd
  let a := Γ.embedding (PresentedGroup.of false)
  let b := Γ.embedding (PresentedGroup.of true)
  let c := a * b
  have haM : a ∈ Γ.embedding.range := ⟨_, rfl⟩
  have hbM : b ∈ Γ.embedding.range := ⟨_, rfl⟩
  have hcM : c ∈ Γ.embedding.range := Γ.embedding.range.mul_mem haM hbM
  obtain ⟨ha₂, hb₃, hc₇⟩ := triangle_relations Γ.embedding
  change a^2 = 1 at ha₂
  change b^3 = 1 at hb₃
  change c^7 = 1 at hc₇
  have hab : ¬ (a = 1 ∧ b = 1) := by
    rintro ⟨ea, eb⟩
    apply triangle_generators_not_both_fix Γ UpperHalfPlane.I
    change a • UpperHalfPlane.I = _ ∧ b • UpperHalfPlane.I = _
    simp [ea, eb]
  obtain ⟨han, hbn, hcn⟩ := triangle_elements_nontrivial a b ha₂ hb₃ hc₇ hab
  have hcn : c ≠ 1 := hcn
  obtain ⟨mc, hmc⟩ := (show Surjective pslQuotient from QuotientGroup.mk_surjective) c
  obtain ⟨p, hp⟩ := fixed_of_order_seven (show pslQuotient mc ≠ 1 by rwa [hmc])
    (show pslQuotient mc ^ 7 = 1 by rwa [hmc])
  rw [hmc] at hp
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq SL(2, ℝ) p UpperHalfPlane.I
  let u := pslQuotient m
  have hie : u • p = UpperHalfPlane.I := hm
  let e := MulAut.conj u
  let H' := Γ.embedding.range.map e.toMonoidHom
  let D' := D.map e.toMonoidHom
  letI : DiscreteTopology D' := discrete_conj D u
  have hle : H' ≤ D' := Subgroup.map_mono hD
  have hact (g : PSL(2, ℝ)) (z : ℍ) : e g • (u • z) = u • (g • z) := by
    simp [e, MulAut.conj_apply, mul_smul]
  let A := e a
  let C := e c
  have hA : A ∈ H' := ⟨a, haM, rfl⟩
  have hC : C ∈ H' := ⟨c, hcM, rfl⟩
  have hCfix : C • UpperHalfPlane.I = UpperHalfPlane.I := by
    change e c • UpperHalfPlane.I = _
    rw [← hie, hact, hp]
  have hAmoves : A • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
    intro he
    change e a • UpperHalfPlane.I = _ at he
    rw [← hie, hact] at he
    have ha : a • p = p := (MulAction.injective u) he
    have hb : b • p = p := by
      apply MulAction.injective a
      change a • (b • p) = a • p
      rw [← mul_smul, ha]
      exact hp
    exact triangle_generators_not_both_fix Γ p ⟨ha, hb⟩
  obtain ⟨mA, hmA⟩ := (show Surjective pslQuotient from QuotientGroup.mk_surjective) A
  obtain ⟨mC, hmC⟩ := (show Surjective pslQuotient from QuotientGroup.mk_surjective) C
  obtain ⟨α, hα, hr⟩ := rotation_of_fixed (show pslQuotient mC • UpperHalfPlane.I =
    UpperHalfPlane.I by rwa [hmC])
  let β := α ^ 2
  have hβ : ‖β‖ = 1 := by simp [β, norm_pow, hα]
  have hrot (z : ℍ) : cayley (C • z : ℍ) = β * cayley z := by
    rw [← hmC, hr, pslQuotient_smul, cayley_rotation_formula]
  have htr : mA.val.trace = 0 := by
    apply sl_trace_zero_of_order_two
    · rw [hmA]
      exact fun h => han (e.injective (h.trans (map_one e).symm))
    · rw [hmA]
      change (e a)^2 = 1
      rw [← map_pow, ha₂, map_one]
  have hprod : pslQuotient (mA * rotationMatrix α hα) = e b := by
    rw [map_mul, ← hr, hmA, hmC]
    change e a * e (a * b) = e b
    rw [← map_mul, ← mul_assoc, ← pow_two, ha₂, one_mul]
  have htr' : ((mA * rotationMatrix α hα).val.trace)^2 = 1 := by
    apply sl_trace_sq_of_order_three
    · rw [hprod]
      exact fun h => hbn (e.injective (h.trans (map_one e).symm))
    · rw [hprod, ← map_pow, hb₃, map_one]
  let q := A • UpperHalfPlane.I
  have hq : 1 < radialCosh q := radialCosh_one_lt hAmoves
  have he : (1 - β.re) * (radialCosh q + 1) = 1 := by
    change (1 - (α^2).re) * (radialCosh (A • UpperHalfPlane.I) + 1) = 1
    rw [← hmA, pslQuotient_smul]
    exact trace_rotation_displacement mA htr α hα htr'
  have hβnonzero : β ≠ 0 := by intro h; simp [h] at hβ
  have hβnonone : β ≠ 1 := by
    intro ee
    rw [ee] at he
    norm_num at he
  have hv : planeVec q ≠ 0 := by
    intro ee
    have eq := planeVec_sq q
    rw [ee, norm_zero] at eq
    nlinarith
  have hβpow : β^7 = 1 := by
    have hC₇ : C ^ (7 : ℕ) = 1 := by
      change (e c)^7 = 1
      rw [← map_pow, hc₇, map_one]
    have eq := planeVec_zpow hβnonzero (planeVec_smul_fix hCfix hrot) (7 : ℤ) q
    rw [show C ^ (7 : ℤ) = 1 by simpa using hC₇, one_smul] at eq
    have ee := mul_right_cancel₀ hv ((eq.symm).trans (one_mul _).symm)
    simpa using ee
  have hβre : 1/2 < β.re := by
    by_contra! hn
    have e₁ : (1/2 : ℝ) * (radialCosh q+1) ≤ (1-β.re)*(radialCosh q+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have harg := rotation_arg_seven β hβ hβnonone hβpow hβre
  exact Subgroup.map_injective e.injective
    (maximal_from_separated_orbit H' D' hle hA hC hCfix hrot hβ harg hq he)

private theorem normalizer_eq_range (Γ : TriangleRealization)
    (K : Subgroup TriangleGroup) [K.Normal] [K.FiniteIndex] :
    (Subgroup.normalizer (K.map Γ.embedding : Set PSL(2, ℝ))) = Γ.embedding.range := by
  apply maximal_triangle Γ
  · simpa only [Subgroup.normalizer_eq_top K, ← MonoidHom.range_eq_map] using
      (Subgroup.le_normalizer_map (H := K) Γ.embedding)
  · exact discrete_normalizer Γ

end Mo59399

theorem OMA.solution : type_of% @OMA.S_mo_59399.main := by
  intro Γ G _ _ f₁ f₂ _ _ hf₁ hf₂ hne ⟨e⟩
  have h₁ : f₁.ker.map Γ.embedding ≤ Γ.embedding.range := Subgroup.map_le_range _ _
  have h₂ : f₂.ker.map Γ.embedding ≤ Γ.embedding.range := Subgroup.map_le_range _ _
  obtain ⟨g, hg⟩ := Mo59399.lift_conjugacy Γ h₁ h₂ hf₁ hf₂ e
  have hnorm₁ := Mo59399.normalizer_eq_range Γ f₁.ker
  have hnorm₂ := Mo59399.normalizer_eq_range Γ f₂.ker
  have hrange : Γ.embedding.range.map (MulAut.conj g) = Γ.embedding.range := by
    calc
      _ = (Subgroup.normalizer (f₁.ker.map Γ.embedding : Set PSL(2, ℝ))).map
          (MulAut.conj g) := congrArg (Subgroup.map (MulAut.conj g : PSL(2, ℝ) →* PSL(2, ℝ))) hnorm₁.symm
      _ = Subgroup.normalizer (f₂.ker.map Γ.embedding : Set PSL(2, ℝ)) := by
        rw [Subgroup.map_normalizer_eq_of_bijective _ (MulAut.conj g).bijective, hg]
      _ = _ := hnorm₂
  have hgΓ := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hrange
  have hself : Subgroup.normalizer (Γ.embedding.range : Set PSL(2, ℝ)) =
      Γ.embedding.range := by
    simpa only [← MonoidHom.range_eq_map] using Mo59399.normalizer_eq_range Γ ⊤
  rw [hself, ← hnorm₁] at hgΓ
  exact hne (Subgroup.map_injective Γ.faithful
    ((Subgroup.mem_normalizer_iff_map_conj_eq.mp hgΓ).symm.trans hg))
