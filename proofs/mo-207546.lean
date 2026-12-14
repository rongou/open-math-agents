import OMAStatements.S_mo_207546

/-
Crux. Let X be the quotient of ℂ² minus zero by z ↦ 2 ^ k • z for k ∈ ℤ,
with the complex atlas of local inverses of the quotient projection.
Define α in each lifted chart by α_z(v) = ∑ i : Fin 2, z_i * conj(v_i)
divided by ∑ i : Fin 2, normSq(z_i). For every smooth complex-valued
function β on X, there exist a chart a and z in its target such that
the exterior derivative of β in that chart minus α_z fails HasType 1.
The same α is smooth, has type (0,1), and its exterior derivative has
type (1,1). Restrict a putative primitive along w ↦ [(exp w, 0)].
The pullback solves ∂̄f = d(conj w) on ℂ and is bounded by compactness.
Liouville applied to exp(conj w - w - f w) yields a contradiction.
-/



open Complex Set

theorem no_bounded_dbar {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hb : Bornology.IsBounded (range f))
    (hd : ∀ w, fderiv ℝ f w I - I * fderiv ℝ f w 1 = -2 * I) : False := by
  let g : ℂ → ℂ := fun w => star w - w - f w
  have hg : Differentiable ℂ g := by
    intro w
    have h : HasFDerivAt g
        ((conjCLE : ℂ →L[ℝ] ℂ) - ContinuousLinearMap.id ℝ ℂ - fderiv ℝ f w) w :=
      (conjCLE.hasFDerivAt.sub (hasFDerivAt_id w)).sub (hf w).hasFDerivAt
    apply (differentiableAt_complex_iff_differentiableAt_real).mpr
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I, smul_eq_mul, sub_self]
    linear_combination -(hd w)
  have hexp : Differentiable ℂ (fun w => exp (g w)) := differentiable_exp.comp hg
  have hbexp : Bornology.IsBounded (range (fun w => exp (g w))) := by
    rw [isBounded_iff_forall_norm_le] at hb ⊢
    obtain ⟨C, hC⟩ := hb
    refine ⟨Real.exp C, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [norm_exp, Real.exp_le_exp]
    have h := (abs_re_le_norm (f w)).trans (hC _ (mem_range_self w))
    simpa [g] using (neg_le_neg (abs_le.mp h).1)
  have hs (w : ℂ) : exp (g w) = exp (g 0) :=
    hexp.apply_eq_apply_of_bounded hbexp w 0
  have hzero (w : ℂ) : deriv g w = 0 := by
    have h := ((hasDerivAt_exp (g w)).comp w (hg w).hasDerivAt).deriv
    change deriv (fun w => exp (g w)) w = exp (g w) * deriv g w at h
    rw [show (fun w => exp (g w)) = fun _ => exp (g 0) from funext hs, deriv_const] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (exp_ne_zero _)
  have hc (w : ℂ) : g w = g 0 :=
    is_const_of_deriv_eq_zero hg hzero w 0
  rw [isBounded_iff_forall_norm_le] at hb
  obtain ⟨C, hC⟩ := hb
  let w : ℂ := (C + ‖g 0‖ + 1 : ℝ) * I
  have hi := congrArg Complex.im (hc w)
  have hfim := (abs_im_le_norm (f w)).trans (hC _ (mem_range_self w))
  have h0im := (abs_im_le_norm (g 0))
  have hC0 := (norm_nonneg (f w)).trans (hC _ (mem_range_self w))
  change ((starRingEnd ℂ) w - w - f w).im = (g 0).im at hi
  rw [sub_im, sub_im, conj_im, show w.im = C + ‖g 0‖ + 1 by simp [w, mul_im]] at hi
  linarith [neg_le_of_abs_le hfim, neg_le_of_abs_le h0im, norm_nonneg (g 0)]

open OMA.S_mo_207546 Set Topology
open scoped Manifold ContDiff

noncomputable section

abbrev E := ComplexModel 2
def Punctured := {z : E // z ≠ 0}

local instance : TopologicalSpace Punctured := inferInstanceAs (TopologicalSpace {z : E // z ≠ 0})
local instance : T2Space Punctured := inferInstanceAs (T2Space {z : E // z ≠ 0})

def puncture : Punctured → E := Subtype.val

theorem puncture_open : IsOpenEmbedding puncture :=
  (isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set E)).isOpenEmbedding_subtypeVal

local instance : LocallyCompactSpace Punctured :=
  puncture_open.locallyCompactSpace

local instance : Nonempty Punctured := ⟨⟨fun _ => 1, fun h =>
  one_ne_zero (congrFun h 0)⟩⟩

abbrev Deck := Multiplicative ℤ

def scale (g : Deck) : ℝ := 2 ^ g.toAdd

theorem scale_pos (g : Deck) : 0 < scale g := zpow_pos (by norm_num) _

local instance : MulAction Deck Punctured where
  smul g z := ⟨scale g • puncture z, smul_ne_zero (scale_pos g).ne' z.2⟩
  one_smul z := Subtype.ext (by
    change (2 : ℝ) ^ (0 : ℤ) • puncture z = puncture z
    simp)
  mul_smul g h z := Subtype.ext (by
    change (2 : ℝ) ^ (g.toAdd + h.toAdd) • puncture z = scale g • (scale h • puncture z)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_smul]
    rfl)

theorem puncture_smul (g : Deck) (z : Punctured) :
    puncture (g • z) = scale g • puncture z := rfl

local instance : ContinuousConstSMul Deck Punctured where
  continuous_const_smul g := by
    apply puncture_open.isInducing.continuous_iff.mpr
    change Continuous (fun z : Punctured => scale g • puncture z)
    exact puncture_open.continuous.const_smul (scale g)

def radius (z : Punctured) : ℝ := Real.log ‖puncture z‖ / Real.log 2

theorem radius_continuous : Continuous radius :=
  (puncture_open.continuous.norm.log fun z => norm_ne_zero_iff.mpr z.2).div_const _

theorem radius_smul (g : Deck) (z : Punctured) :
    radius (g • z) = (g.toAdd : ℝ) + radius z := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [radius, puncture_smul, norm_smul, Real.norm_of_nonneg (scale_pos g).le,
    Real.log_mul (scale_pos g).ne' (show ‖puncture z‖ ≠ 0 from norm_ne_zero_iff.mpr z.2), add_div]
  rw [show Real.log (scale g) = (g.toAdd : ℝ) * Real.log 2 by
    simp [scale, Real.log_zpow]]
  rw [mul_div_cancel_right₀ _ hlog]
  rfl

local instance : IsCancelSMul Deck Punctured where
  right_cancel' g h z eq := by
    have heq := congrArg radius eq
    rw [radius_smul, radius_smul, add_left_inj, Int.cast_inj] at heq
    exact Multiplicative.toAdd.injective heq

local instance : ProperlyDiscontinuousSMul Deck Punctured where
  finite_disjoint_inter_image {K L} hK hL := by
    let S := (fun x : Punctured × Punctured => radius x.2 - radius x.1) '' (K ×ˢ L)
    have hS : IsCompact S :=
      (hK.prod hL).image ((radius_continuous.comp continuous_snd).sub
        (radius_continuous.comp continuous_fst))
    obtain ⟨a, ha⟩ := hS.bddBelow
    obtain ⟨b, hb⟩ := hS.bddAbove
    obtain ⟨u, hu⟩ := exists_int_le a
    obtain ⟨v, hv⟩ := exists_int_ge b
    refine ((finite_Icc u v).preimage Multiplicative.toAdd.injective.injOn).subset ?_
    rintro g ⟨_, ⟨z, hz, rfl⟩, hgz⟩
    have hmem : (g.toAdd : ℝ) ∈ S := ⟨(z, g • z), ⟨hz, hgz⟩, by simp [radius_smul]⟩
    exact ⟨by exact_mod_cast hu.trans (ha hmem), by exact_mod_cast (hb hmem).trans hv⟩

def Hopf := Quotient (MulAction.orbitRel Deck Punctured)

local instance : TopologicalSpace Hopf :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel Deck Punctured)))
local instance : T2Space Hopf :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel Deck Punctured)))
local instance : Nonempty Hopf := ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty Punctured))⟩

def project : Punctured → Hopf := Quotient.mk _

theorem project_cover : IsQuotientCoveringMap project Deck :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem project_local : IsLocalHomeomorph project := project_cover.isCoveringMap.isLocalHomeomorph

local instance : CompactSpace Hopf := by
  let K : Set Punctured := {z | ‖puncture z‖ ∈ Icc 1 2}
  have hK : IsCompact K := by
    let L : Set E := {z | ‖z‖ ∈ Icc 1 2}
    have hL : IsCompact L := by
      apply (isCompact_closedBall (0 : E) 2).of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm)
      intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    exact puncture_open.isEmbedding.isCompact_iff.mpr (by
      rw [show puncture '' K = L by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hz
          have hne : z ≠ 0 := by
            intro eq
            have := hz.1
            norm_num [eq] at this
          exact ⟨⟨z, hne⟩, hz, rfl⟩]
      exact hL)
  refine ⟨?_⟩
  rw [← show project '' K = univ from eq_univ_of_forall fun x => ?_]
  · exact hK.image project_cover.continuous
  obtain ⟨z, rfl⟩ := project_cover.surjective x
  obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr z.2)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨Multiplicative.ofAdd (-k) • z, ?_, project_cover.map_smul _⟩
  change ‖scale (Multiplicative.ofAdd (-k)) • puncture z‖ ∈ Icc (1 : ℝ) 2
  rw [norm_smul, Real.norm_of_nonneg (scale_pos _).le]
  change 1 ≤ (2 : ℝ) ^ (-k) * ‖puncture z‖ ∧ (2 : ℝ) ^ (-k) * ‖puncture z‖ ≤ 2
  rw [zpow_neg, inv_mul_eq_div]
  have hp : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  refine ⟨(le_div_iff₀ hp).mpr (by simpa [puncture] using hk₁),
    ((div_lt_iff₀ hp).mpr ?_).le⟩
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] at hk₂
  exact hk₂

def pick (x : Hopf) : Punctured := Function.surjInv project_cover.surjective x

theorem project_pick (x : Hopf) : project (pick x) = x :=
  Function.rightInverse_surjInv project_cover.surjective x

def liftAt (x : Hopf) : OpenPartialHomeomorph Hopf Punctured :=
  project_local.localInverseAt (pick x)

def liftPuncture : OpenPartialHomeomorph Punctured E :=
  puncture_open.toOpenPartialHomeomorph puncture

def hopfChart (x : Hopf) : OpenPartialHomeomorph Hopf E :=
  (liftAt x).trans (liftPuncture)

theorem hopfChart_source (x : Hopf) : (hopfChart x).source = (liftAt x).source := by
  simp [hopfChart, OpenPartialHomeomorph.trans_source, liftPuncture]

theorem hopfChart_apply (x y : Hopf) :
    hopfChart x y = puncture (liftAt x y) := by
  simp [hopfChart, liftPuncture, OpenPartialHomeomorph.trans_apply, Function.comp_def]

theorem hopfChart_symm (x : Hopf) (z : E) :
    (hopfChart x).symm z = project (liftPuncture.symm z) := by
  change (liftAt x).symm (liftPuncture.symm z) = _
  simp [liftAt]

theorem liftPuncture_symm_mem {x : Hopf} {z : E} (hz : z ∈ (hopfChart x).target) :
    z ∈ liftPuncture.target := by
  rw [hopfChart, OpenPartialHomeomorph.trans_target] at hz
  exact hz.1

theorem project_liftAt {x y : Hopf} (hy : y ∈ (hopfChart x).source) :
    project (liftAt x y) = y :=
  project_local.apply_localInverseAt_of_mem ((hopfChart_source x) ▸ hy)

local instance : ChartedSpace E Hopf where
  atlas := range hopfChart
  chartAt := hopfChart
  mem_chart_source x := by
    rw [hopfChart_source]
    have h : project (pick x) ∈ (liftAt x).source :=
      project_local.apply_self_mem_localInverseAt_source
    exact Eq.mp (congrArg (fun y : Hopf => y ∈ (liftAt x).source) (project_pick x)) h
  chart_mem_atlas x := mem_range_self x

theorem eventually_deck {X : Type*} [TopologicalSpace X] {a b : X → Punctured} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (he : ∀ᶠ y in 𝓝 x, project (a y) = project (b y)) :
    ∃ g : Deck, a =ᶠ[𝓝 x] fun y => g • b y := by
  have heq : project (a x) = project (b x) := he.self_of_nhds
  obtain ⟨g, hg⟩ := project_cover.apply_eq_iff_mem_orbit.mp heq
  change g • b x = a x at hg
  refine ⟨g, ?_⟩
  let U := (project_local.localInverseAt (a x)).target
  have hU : U ∈ 𝓝 (a x) :=
    (project_local.localInverseAt (a x)).open_target.mem_nhds
      project_local.self_mem_localInverseAt_target
  have haU : ∀ᶠ y in 𝓝 x, a y ∈ U := ha hU
  have hbU : ∀ᶠ y in 𝓝 x, g • b y ∈ U :=
    ((continuous_const_smul g).continuousAt.comp hb) (show U ∈ 𝓝 (g • b x) by
      rw [hg]
      exact hU)
  filter_upwards [haU, hbU, he] with y hay hby hey
  exact project_local.injOn_localInverseAt_target hay hby (hey.trans (project_cover.map_smul g).symm)

theorem hopf_transition_eventually {x y : Hopf} {z : E}
    (hz : z ∈ (hopfChart x).symm.source)
    (hy : (hopfChart x).symm z ∈ (hopfChart y).source) :
    ∃ g : Deck, (hopfChart y) ∘ (hopfChart x).symm =ᶠ[𝓝 z] fun w => scale g • w := by
  have hp : z ∈ liftPuncture.target := liftPuncture_symm_mem hz
  have hα : ContinuousAt (liftAt y ∘ (hopfChart x).symm) z :=
    ((liftAt y).continuousOn.continuousAt
      ((liftAt y).open_source.mem_nhds ((hopfChart_source y) ▸ hy))).comp
      ((hopfChart x).continuousOn_symm.continuousAt ((hopfChart x).open_target.mem_nhds hz))
  have hβ : ContinuousAt liftPuncture.symm z :=
    liftPuncture.continuousOn_symm.continuousAt (liftPuncture.open_target.mem_nhds hp)
  have he : ∀ᶠ w in 𝓝 z,
      project ((liftAt y ∘ (hopfChart x).symm) w) = project (liftPuncture.symm w) := by
    have hnear : ∀ᶠ w in 𝓝 z, (hopfChart x).symm w ∈ (hopfChart y).source :=
      ((hopfChart x).continuousOn_symm.continuousAt ((hopfChart x).open_target.mem_nhds hz))
        ((hopfChart y).open_source.mem_nhds hy)
    filter_upwards [hnear] with w hw
    exact (project_liftAt hw).trans (hopfChart_symm x w)
  obtain ⟨g, hg⟩ := eventually_deck hα hβ he
  refine ⟨g, ?_⟩
  filter_upwards [hg, liftPuncture.open_target.mem_nhds hp] with w hw hw'
  change hopfChart y ((hopfChart x).symm w) = _
  rw [hopfChart_apply, ← Function.comp_apply (f := liftAt y), hw, puncture_smul]
  congr 1
  rw [← puncture_open.toOpenPartialHomeomorph_apply puncture]
  exact liftPuncture.right_inv hw'

theorem scale_csmul (g : Deck) (w : E) : scale g • w = (scale g : ℂ) • w := by
  ext i
  simp [Complex.real_smul]

local instance : IsManifold 𝓘(ℂ, E) ω Hopf := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [mfld_simps]
  apply (OpenPartialHomeomorph.open_source ((hopfChart x).symm.trans (hopfChart y))).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨g, hg⟩ := hopf_transition_eventually hz.1 hz.2
  have h : ContDiffAt ℂ ω (fun w : E => (scale g : ℂ) • w) z :=
    ((scale g : ℂ) • ContinuousLinearMap.id ℂ E).contDiff.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [hg] with w hw
  exact hw.trans (scale_csmul g w)

def J : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

theorem J_apply (v : E) : J v = I • v := rfl

theorem J_J (v : E) : J (J v) = -v := by
  simp [J_apply, smul_smul, I_mul_I]

def oneForm : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] AlternatingForm 2 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

theorem oneForm_apply (L : E →L[ℝ] ℂ) (v : Fin 1 → E) :
    oneForm L v = L (v 0) := rfl

def dbarLinear (L : E →L[ℝ] ℂ) : E →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (L + I • L.comp J)

theorem dbarLinear_apply (L : E →L[ℝ] ℂ) (v : E) :
    dbarLinear L v = (2 : ℂ)⁻¹ * (L v + I * L (J v)) := rfl

theorem dbar_hasType (L : E →L[ℝ] ℂ) : HasType 0 (oneForm (dbarLinear L)) := by
  intro v
  simp only [Fin.sum_univ_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_sub, oneForm_apply,
    Function.update_self, dbarLinear_apply]
  rw [← J_apply, J_J, map_neg, neg_mul, one_mul]
  linear_combination ((2 : ℂ)⁻¹ * L (J (v 0))) * Complex.I_mul_I

def localDBar (u : E → ℂ) (z : E) : AlternatingForm 2 1 :=
  oneForm (dbarLinear (fderiv ℝ u z))

theorem dbar_smooth {u : E → ℂ} {z : E} (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (localDBar u) z := by
  have hd := hu.fderiv_right (m := ∞) (by simp)
  apply oneForm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
  exact ((hd.add ((hd.clm_comp contDiffAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

theorem extDeriv_oneForm {L : E → E →L[ℝ] ℂ} {z : E}
    (hL : DifferentiableAt ℝ L z) (v : Fin 2 → E) :
    extDeriv (fun w => oneForm (L w)) z v =
      fderiv ℝ (fun w => L w (v 1)) z (v 0) -
        fderiv ℝ (fun w => L w (v 0)) z (v 1) := by
  have hd : DifferentiableAt ℝ (fun x => oneForm (L x)) z :=
    oneForm.toContinuousLinearEquiv.differentiableAt.comp z hL
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  simp [oneForm_apply, Fin.removeNth, Fin.succAbove, Fin.lt_def, sub_eq_add_neg, Fin.tail]

theorem dbar_closed {u : E → ℂ} {z : E} (hu : ContDiffAt ℝ ∞ u z) :
    HasType 1 (extDeriv (localDBar u) z) := by
  let D := fderiv ℝ (fderiv ℝ u) z
  have symm (v w : E) : D v w = D w v :=
    hu.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have heval (w : E) : HasFDerivAt (fun x => fderiv ℝ u x w) ((ContinuousLinearMap.apply ℝ ℂ w).comp D) z :=
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z hd.hasFDerivAt
  have hcalc (v w : E) :
      fderiv ℝ (fun x => dbarLinear (fderiv ℝ u x) w) z v =
        (2 : ℂ)⁻¹ * (D v w + I * D v (J w)) := by
    simp only [dbarLinear_apply]
    have h := ((heval w).add ((heval (J w)).const_smul I)).const_smul ((2 : ℂ)⁻¹)
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) h.fderiv
  have hdiff : DifferentiableAt ℝ (fun x => dbarLinear (fderiv ℝ u x)) z :=
    (hd.add ((hd.clm_comp (differentiableAt_const J)).const_smul I)).const_smul ((2 : ℂ)⁻¹)
  have hvalue (v : Fin 2 → E) :
      extDeriv (localDBar u) z v =
        (2 : ℂ)⁻¹ * I * (D (v 0) (J (v 1)) - D (v 1) (J (v 0))) := by
    change extDeriv (fun x => oneForm (dbarLinear (fderiv ℝ u x))) z v = _
    rw [extDeriv_oneForm hdiff, hcalc, hcalc, symm (v 0) (v 1)]
    ring
  intro v
  rw [Fin.sum_univ_two]
  simp only [hvalue, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Nat.cast_one, Nat.cast_ofNat,
    mul_one, sub_self, zero_mul]
  simp only [← J_apply, J_J, map_neg]
  rw [symm (v 0) (v 1), symm (J (v 0)) (J (v 1))]
  ring

def radiusSq (z : E) : ℝ := normSq (z 0) + normSq (z 1)

theorem radiusSq_pos {z : E} (hz : z ≠ 0) : 0 < radiusSq z := by
  have h0 := normSq_nonneg (z 0)
  have h1 := normSq_nonneg (z 1)
  by_contra! h
  have h' : normSq (z 0) + normSq (z 1) ≤ 0 := h
  apply hz
  ext i
  fin_cases i
  · exact (normSq_eq_zero.mp (by linarith) : z 0 = 0)
  · exact (normSq_eq_zero.mp (by linarith) : z 1 = 0)

def potential (z : E) : ℂ := (Real.log (radiusSq z) : ℝ)

theorem potential_smooth {z : E} (hz : z ≠ 0) : ContDiffAt ℝ ∞ potential z := by
  have hd : ContDiff ℝ ∞ radiusSq := by
    unfold radiusSq
    have hs : ContDiff ℝ ∞ Complex.normSq := by
      change ContDiff ℝ ∞ (fun w : ℂ => w.re * w.re + w.im * w.im)
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact (hs.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).add
      (hs.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (hd.contDiffAt.log (radiusSq_pos hz).ne')

theorem potential_scale {z : E} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    potential ((c : ℂ) • z) = potential z + (Real.log (c * c) : ℂ) := by
  have h : radiusSq ((c : ℂ) • z) = (c * c) * radiusSq z := by
    simp [radiusSq, Pi.smul_apply, smul_eq_mul, normSq_mul, normSq_ofReal, mul_add]
  simp only [potential, h, Real.log_mul (mul_pos hc hc).ne' (radiusSq_pos hz).ne', ofReal_add]
  ring

def scaleLinear (g : Deck) : E →L[ℂ] E :=
  (scale g : ℂ) • ContinuousLinearMap.id ℂ E

theorem scaleLinear_apply (g : Deck) (v : E) : scaleLinear g v = (scale g : ℂ) • v := rfl

theorem dbar_scale (g : Deck) {z : E} (hz : z ≠ 0) (v : E) :
    dbarLinear (fderiv ℝ potential (scaleLinear g z)) (scaleLinear g v) =
      dbarLinear (fderiv ℝ potential z) v := by
  have hn : scaleLinear g z ≠ 0 :=
    smul_ne_zero (by exact_mod_cast (scale_pos g).ne') hz
  have hd := ((potential_smooth hn).differentiableAt (by simp)).hasFDerivAt.comp z
    ((scaleLinear g).restrictScalars ℝ).hasFDerivAt
  have he : (potential ∘ scaleLinear g) =ᶠ[𝓝 z]
      (fun w => potential w + (Real.log (scale g * scale g) : ℂ)) := by
    filter_upwards [(isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set E)).mem_nhds hz]
      with w hw
    exact potential_scale hw (scale_pos g)
  have hc := ((potential_smooth hz).differentiableAt (by simp)).hasFDerivAt.add_const
    (Real.log (scale g * scale g) : ℂ)
  have hd_eq : (fderiv ℝ potential (scaleLinear g z)).comp ((scaleLinear g).restrictScalars ℝ) =
      fderiv ℝ potential z :=
    hd.fderiv.symm.trans ((Filter.EventuallyEq.fderiv_eq he).trans hc.fderiv)
  have hJ : scaleLinear g (J v) = J (scaleLinear g v) := by
    simp only [J_apply, map_smul]
  rw [dbarLinear_apply, dbarLinear_apply, ← hJ]
  exact congrArg₂ (fun a b => (2 : ℂ)⁻¹ * (a + I * b))
    (congrArg (fun l : E →L[ℝ] ℂ => l v) hd_eq)
    (congrArg (fun l : E →L[ℝ] ℂ => l (J v)) hd_eq)

theorem hopfChart_ne_zero {x : Hopf} {z : E} (hz : z ∈ (hopfChart x).target) : z ≠ 0 := by
  have h := liftPuncture_symm_mem hz
  rw [liftPuncture, puncture_open.toOpenPartialHomeomorph_target] at h
  obtain ⟨z', rfl⟩ := h
  exact z'.2

def hopfForm : Form Hopf 2 1 :=
  fun x => localDBar potential (hopfChart x x)

theorem hopfForm_inChart (a : Hopf) {z : E} (hz : z ∈ (hopfChart a).target) :
    inChart hopfForm a z = localDBar potential z := by
  let x := (hopfChart a).symm z
  obtain ⟨g, hg⟩ := hopf_transition_eventually hz (mem_chart_source E x)
  have he : (hopfChart x) ∘ (hopfChart a).symm =ᶠ[𝓝 z] scaleLinear g := by
    filter_upwards [hg] with w hw
    exact hw.trans (scale_csmul g w)
  have hd : fderiv ℂ ((hopfChart x) ∘ (hopfChart a).symm) z = scaleLinear g :=
    (Filter.EventuallyEq.fderiv_eq he).trans (scaleLinear g).fderiv
  have hx : hopfChart x x = scaleLinear g z := he.self_of_nhds
  ext v
  change (localDBar potential (hopfChart x x)).compContinuousLinearMap
    ((fderiv ℂ ((hopfChart x) ∘ (hopfChart a).symm) z).restrictScalars ℝ) v =
    localDBar potential z v
  rw [hd, hx]
  exact dbar_scale g (hopfChart_ne_zero hz) (v 0)

theorem hopfForm_smooth : IsSmoothOfType 0 hopfForm := by
  refine ⟨fun x => dbar_hasType _, ?_⟩
  intro a
  intro z hz
  have hEq : inChart hopfForm a =ᶠ[𝓝 z] localDBar potential := by
    filter_upwards [(hopfChart a).open_target.mem_nhds hz] with w hw
    exact hopfForm_inChart a hw
  exact ((dbar_smooth (potential_smooth (hopfChart_ne_zero hz))).congr_of_eventuallyEq hEq).contDiffWithinAt

theorem hopfForm_closed : IsDBarOf 0 hopfForm 0 := by
  intro a z hz
  change HasType 1 (extDerivWithin (inChart hopfForm a) (hopfChart a).target z -
    inChart (0 : Form Hopf 2 2) a z)
  have hzero : inChart (0 : Form Hopf 2 2) a z = 0 := by ext; rfl
  rw [hzero, sub_zero, extDerivWithin, fderivWithin_of_isOpen (hopfChart a).open_target hz,
    ← extDeriv]
  have hEq : inChart hopfForm a =ᶠ[𝓝 z] localDBar potential := by
    filter_upwards [(hopfChart a).open_target.mem_nhds hz] with w hw
    exact hopfForm_inChart a hw
  rw [hEq.extDeriv_eq]
  exact dbar_closed (potential_smooth (hopfChart_ne_zero hz))

def formValue (β : Form Hopf 2 0) (x : Hopf) : ℂ := β x Fin.elim0

def localValue (β : Form Hopf 2 0) (a : Hopf) (z : E) : ℂ :=
  formValue β ((hopfChart a).symm z)

theorem inChart_zeroForm (β : Form Hopf 2 0) (a : Hopf) :
    inChart β a = fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (localValue β a z) := by
  funext z
  ext v
  change β ((hopfChart a).symm z) _ = β ((hopfChart a).symm z) Fin.elim0
  congr 1
  exact Subsingleton.elim _ _

theorem localValue_smooth {β : Form Hopf 2 0} (hs : IsSmoothOfType 0 β)
    {a : Hopf} {z : E} (hz : z ∈ (hopfChart a).target) : ContDiffAt ℝ ∞ (localValue β a) z := by
  have hd : ContDiffOn ℝ ∞ (inChart β a) (hopfChart a).target := hs.2 a
  rw [inChart_zeroForm] at hd
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (hd.contDiffAt ((hopfChart a).open_target.mem_nhds hz))

theorem formValue_continuous {β : Form Hopf 2 0} (hs : IsSmoothOfType 0 β) :
    Continuous (formValue β) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : x ∈ (hopfChart x).source := mem_chart_source E x
  have hz := (hopfChart x).map_source hx
  refine ((localValue_smooth hs hz).continuousAt.comp
    ((hopfChart x).continuousAt hx)).congr ?_
  filter_upwards [(hopfChart x).open_source.mem_nhds hx] with y hy
  exact congrArg (formValue β) ((hopfChart x).left_inv hy)

theorem localValue_dbar {β : Form Hopf 2 0} (he : IsDBarOf 0 β hopfForm)
    {a : Hopf} {z : E} (hz : z ∈ (hopfChart a).target) (v : E) :
    let L := fderiv ℝ (localValue β a) z - fderiv ℝ potential z
    L (J v) = I * L v := by
  have h := he a z hz
  change HasType 1 (extDerivWithin (inChart β a) (hopfChart a).target z - inChart hopfForm a z) at h
  rw [inChart_zeroForm, extDerivWithin_constOfIsEmpty _
    ((hopfChart a).open_target.uniqueDiffWithinAt hz),
    fderivWithin_of_isOpen (hopfChart a).open_target hz, hopfForm_inChart a hz] at h
  specialize h (fun _ => v)
  simp only [Nat.zero_add, Nat.cast_one] at h
  change (∑ i : Fin 1, (oneForm (fderiv ℝ (localValue β a) z) -
    localDBar potential z) (Function.update (fun _ => v) i (I • v))) =
      ((2 * (1 : ℂ) - (1 : ℂ)) * I) *
      (oneForm (fderiv ℝ (localValue β a) z) - localDBar potential z) (fun _ => v) at h
  simp only [Fin.sum_univ_one, ContinuousAlternatingMap.sub_apply, localDBar, oneForm_apply,
    Function.update_self, ← J_apply, dbarLinear_apply, J_J, map_neg] at h
  have hh : (2 * (1 : ℂ) - 1) * I = I := by ring
  rw [hh] at h
  simp only [ContinuousLinearMap.sub_apply]
  linear_combination h - ((2 : ℂ)⁻¹ * fderiv ℝ potential z (J v)) * I_mul_I

def expLine (w : ℂ) : E := ![Complex.exp w, 0]

theorem expLine_ne_zero (w : ℂ) : expLine w ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero w (congrFun h 0)

def expLift (w : ℂ) : Punctured := ⟨expLine w, expLine_ne_zero w⟩

theorem expLine_diff : Differentiable ℂ expLine := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [expLine]
  all_goals fun_prop

theorem expLift_continuous : Continuous expLift :=
  expLine_diff.continuous.subtype_mk _

theorem expCurve_eventually (w : ℂ) :
    ∃ g : Deck, (hopfChart (project (expLift w))) ∘ project ∘ expLift =ᶠ[𝓝 w]
      scaleLinear g ∘ expLine := by
  let a := project (expLift w)
  have ha : a ∈ (hopfChart a).source := mem_chart_source E a
  have hpa : Continuous (project ∘ expLift) :=
    project_cover.isCoveringMap.continuous.comp expLift_continuous
  have hmem : ∀ᶠ t in 𝓝 w, project (expLift t) ∈ (hopfChart a).source :=
    hpa.continuousAt ((hopfChart a).open_source.mem_nhds ha)
  have hcont : ContinuousAt (liftAt a ∘ project ∘ expLift) w :=
    ((liftAt a).continuousAt (hopfChart_source a ▸ ha)).comp hpa.continuousAt
  obtain ⟨g, hg⟩ := eventually_deck hcont expLift_continuous.continuousAt (by
    filter_upwards [hmem] with t ht
    exact project_liftAt ht)
  refine ⟨g, ?_⟩
  filter_upwards [hg] with t ht
  change hopfChart a (project (expLift t)) = scaleLinear g (expLine t)
  rw [hopfChart_apply]
  exact (congrArg puncture ht).trans ((puncture_smul g (expLift t)).trans (scale_csmul g (expLine t)))

theorem potential_expLine (w : ℂ) : potential (expLine w) = (2 : ℂ) * (w.re : ℂ) := by
  have hr : radiusSq (expLine w) = Real.exp (w.re + w.re) := by
    simp [radiusSq, expLine, normSq_eq_norm_sq, norm_exp, pow_two, Real.exp_add]
  rw [potential, hr, Real.log_exp, ofReal_add]
  ring

theorem potential_expCurve (g : Deck) (w : ℂ) :
    potential (scaleLinear g (expLine w)) =
      (2 : ℂ) * (w.re : ℂ) + (Real.log (scale g * scale g) : ℂ) := by
  rw [scaleLinear_apply, potential_scale (expLine_ne_zero w) (scale_pos g), potential_expLine]

theorem hopf_noPrimitive : ¬ (∃ β : Form Hopf 2 0, IsSmoothOfType 0 β ∧ IsDBarOf 0 β hopfForm) := by
  rintro ⟨β, hs, he⟩
  let f : ℂ → ℂ := formValue β ∘ project ∘ expLift
  have hb : Bornology.IsBounded (range f) :=
    (isCompact_range (formValue_continuous hs)).isBounded.subset (range_comp_subset_range _ _)
  have hloc (w : ℂ) :
      DifferentiableAt ℝ f w ∧ fderiv ℝ f w I - I * fderiv ℝ f w 1 = -2 * I := by
    let a := project (expLift w)
    obtain ⟨g, hg⟩ := expCurve_eventually w
    let c := scaleLinear g ∘ expLine
    have hgc : (hopfChart a) ∘ project ∘ expLift =ᶠ[𝓝 w] c := hg
    have ha : a ∈ (hopfChart a).source := mem_chart_source E a
    have hz : c w ∈ (hopfChart a).target := by
      rw [← hgc.self_of_nhds]
      exact (hopfChart a).map_source ha
    have hpa : Continuous (project ∘ expLift) :=
      project_cover.isCoveringMap.continuous.comp expLift_continuous
    have hf : f =ᶠ[𝓝 w] localValue β a ∘ c := by
      filter_upwards [hgc, hpa.continuousAt ((hopfChart a).open_source.mem_nhds ha)] with t ht hta
      change formValue β (project (expLift t)) = formValue β ((hopfChart a).symm (c t))
      rw [← ht]
      exact congrArg (formValue β) ((hopfChart a).left_inv hta).symm
    have hc : DifferentiableAt ℂ c w :=
      (scaleLinear g).differentiableAt.comp w (expLine_diff w)
    let D := fderiv ℂ c w
    have hD : HasFDerivAt c (D.restrictScalars ℝ) w := hc.hasFDerivAt.restrictScalars ℝ
    have hβ := ((localValue_smooth hs hz).differentiableAt (by simp)).hasFDerivAt.comp w hD
    have hβ' := hβ.congr_of_eventuallyEq hf
    have hu := ((potential_smooth (hopfChart_ne_zero hz)).differentiableAt (by simp)).hasFDerivAt.comp w hD
    let R : ℂ →L[ℝ] ℂ := (2 : ℂ) • Complex.ofRealCLM.comp Complex.reCLM
    have hR : HasFDerivAt (potential ∘ c) R w := by
      apply (R.hasFDerivAt.add_const (Real.log (scale g * scale g) : ℂ)).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (potential_expCurve g)
    have hpot (v : ℂ) : fderiv ℝ potential (c w) (D v) = R v :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hu.fderiv.symm.trans hR.fderiv)
    have hDI : D I = J (D 1) := by
      rw [J_apply, ← map_smul, smul_eq_mul, mul_one]
    have hcr := localValue_dbar he hz (D 1)
    simp only [ContinuousLinearMap.sub_apply] at hcr
    rw [← hDI, hpot, hpot] at hcr
    refine ⟨hβ'.differentiableAt, ?_⟩
    rw [hβ'.fderiv]
    change fderiv ℝ (localValue β a) (c w) (D I) -
      I * fderiv ℝ (localValue β a) (c w) (D 1) = -2 * I
    have hRI : R I = 0 := by simp [R, smul_eq_mul]
    have hR1 : R 1 = 2 := by simp [R, smul_eq_mul]
    rw [hRI, hR1] at hcr
    linear_combination hcr
  exact no_bounded_dbar (fun w => (hloc w).1) hb fun w => (hloc w).2

open Matrix
open scoped MatrixGroups Matrix.Norms.Elementwise

abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev E3 := ComplexModel 3

local instance : TopologicalSpace SL2C :=
  inferInstanceAs (TopologicalSpace {A : Mat2 // A.det = 1})

theorem slInducing : IsInducing (fun A : SL2C => A.val) := IsInducing.subtypeVal
theorem slVal_continuous : Continuous (fun A : SL2C => A.val) := slInducing.continuous

local instance : IsTopologicalGroup SL2C where
  continuous_mul := by
    apply slInducing.continuous_iff.mpr
    change Continuous (fun x : SL2C × SL2C => x.1.val * x.2.val)
    exact slVal_continuous.comp continuous_fst |>.matrix_mul (slVal_continuous.comp continuous_snd)
  continuous_inv := by
    apply slInducing.continuous_iff.mpr
    change Continuous (fun A : SL2C => A.val.adjugate)
    exact slVal_continuous.matrix_adjugate

def slSelect (A : Mat2) : E3 := ![A 0 0, A 0 1, A 1 0]

def slFill (v : E3) : Mat2 :=
  !![v 0, v 1; v 2, (1 + v 1 * v 2) / v 0]

theorem slFill_det {v : E3} (hv : v 0 ≠ 0) : (slFill v).det = 1 := by
  rw [slFill, Matrix.det_fin_two_of]
  field_simp
  ring

theorem slFill_select {A : SL2C} (hA : A 0 0 ≠ 0) : slFill (slSelect A.val) = A.val := by
  have hd := A.prop
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slFill, slSelect, Matrix.of_apply]
  apply (div_eq_iff hA).mpr
  linear_combination -hd

def slRecover (v : E3) : SL2C :=
  if hv : v 0 ≠ 0 then ⟨slFill v, slFill_det hv⟩ else 1

theorem slRecover_val {v : E3} (hv : v 0 ≠ 0) : (slRecover v).val = slFill v := by
  simp [slRecover, hv]

theorem slSelect_continuous : Continuous slSelect := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [slSelect]
  all_goals fun_prop

theorem slFill_contDiffAt {v : E3} (hv : v 0 ≠ 0) : ContDiffAt ℂ ω slFill v := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [slFill, Matrix.of_apply]
  all_goals fun_prop (disch := exact hv)

def slCore : OpenPartialHomeomorph SL2C E3 where
  toPartialEquiv :=
    { toFun := fun A => slSelect A.val
      invFun := slRecover
      source := {A | A 0 0 ≠ 0}
      target := {v | v 0 ≠ 0}
      map_source' := by intro A hA; exact hA
      map_target' := by
        intro v hv
        change (slRecover v).val 0 0 ≠ 0
        rw [slRecover_val hv]
        exact hv
      left_inv' := by
        intro A hA
        apply Subtype.ext
        rw [slRecover_val (show slSelect A.val 0 ≠ 0 from hA)]
        exact slFill_select hA
      right_inv' := by
        intro v hv
        change slSelect (slRecover v).val = v
        rw [slRecover_val hv]
        funext i
        fin_cases i <;> rfl }
  open_source := isOpen_ne_fun ((slVal_continuous.matrix_elem 0) 0) continuous_const
  open_target := isOpen_ne_fun (continuous_apply 0) continuous_const
  continuousOn_toFun := (slSelect_continuous.comp slVal_continuous).continuousOn
  continuousOn_invFun := by
    apply slInducing.continuousOn_iff.mpr
    refine ContinuousOn.congr (fun v hv => (slFill_contDiffAt hv).continuousAt.continuousWithinAt) ?_
    intro v hv
    exact slRecover_val hv

def slChart (g : SL2C) : OpenPartialHomeomorph SL2C E3 :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans slCore

local instance : ChartedSpace E3 SL2C where
  atlas := range slChart
  chartAt := slChart
  mem_chart_source g := by
    change g ∈ univ ∩ (g⁻¹ * ·) ⁻¹' {A : SL2C | A 0 0 ≠ 0}
    have he : g⁻¹ * g = 1 := inv_mul_cancel g
    change g ∈ univ ∩ {h : SL2C | (g⁻¹ * h) 0 0 ≠ 0}
    refine ⟨mem_univ _, ?_⟩
    change (g⁻¹ * g) 0 0 ≠ 0
    rw [he]
    simp [Matrix.SpecialLinearGroup.coe_one]
  chart_mem_atlas g := mem_range_self g

theorem slChart_apply (g h : SL2C) : slChart g h = slSelect (g⁻¹.val * h.val) := rfl

theorem slChart_symm_val (g : SL2C) {v : E3} (hv : v ∈ (slChart g).target) :
    ((slChart g).symm v).val = g.val * slFill v := by
  have hv' : v 0 ≠ 0 := hv.1
  change (g⁻¹⁻¹ * slRecover v).val = _
  rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, slRecover_val hv']

theorem slSelect_contDiff : ContDiff ℂ ω slSelect := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [slSelect]
  all_goals fun_prop

theorem matConsMul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {F H : X → Mat2}
    {x : X} (hF : ContDiffAt ℂ ω F x) (hH : ContDiffAt ℂ ω H x) :
    ContDiffAt ℂ ω (fun y => F y * H y) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ =>
    ((contDiffAt_pi.mp ((contDiffAt_pi.mp hF) i)) k).mul
      ((contDiffAt_pi.mp ((contDiffAt_pi.mp hH) k)) j)

theorem slChart_symm_contDiffAt (g : SL2C) {v : E3} (hv : v ∈ (slChart g).target) :
    ContDiffAt ℂ ω (fun w => ((slChart g).symm w).val) v := by
  apply (matConsMul (contDiffAt_const (c := g.val)) (slFill_contDiffAt (show v 0 ≠ 0 from hv.1))).congr_of_eventuallyEq
  filter_upwards [(slChart g).open_target.mem_nhds hv] with w hw
  exact slChart_symm_val g hw

theorem matAdjContDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X → Mat2}
    {x : X} (hF : ContDiffAt ℂ ω F x) : ContDiffAt ℂ ω (fun y => (F y).adjugate) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.of_apply]
  · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hF 1)) 1
  · exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hF 0)) 1).neg
  · exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hF 1)) 0).neg
  · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hF 0)) 0

local instance : IsManifold 𝓘(ℂ, E3) ω SL2C := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
  simp only [mfld_simps]
  apply (OpenPartialHomeomorph.open_source ((slChart g).symm.trans (slChart h))).contDiffOn_iff.mpr
  intro v hv
  exact slSelect_contDiff.contDiffAt.comp v
    (matConsMul contDiffAt_const (slChart_symm_contDiffAt g hv.1))

local instance : LieGroup 𝓘(ℂ, E3) ω SL2C where
  contMDiff_mul := by
    intro x
    rw [contMDiffAt_iff, extChartAt_prod]
    refine ⟨continuous_mul.continuousAt, ?_⟩
    change ContDiffWithinAt ℂ ω
      (fun v : E3 × E3 => slSelect ((x.1 * x.2)⁻¹.val *
        (((slChart x.1).symm v.1).val * ((slChart x.2).symm v.2).val))) _
      (slChart x.1 x.1, slChart x.2 x.2)
    have h1 := slChart_symm_contDiffAt x.1 ((slChart x.1).map_source (mem_chart_source E3 x.1))
    have h2 := slChart_symm_contDiffAt x.2 ((slChart x.2).map_source (mem_chart_source E3 x.2))
    let v : E3 × E3 := (slChart x.1 x.1, slChart x.2 x.2)
    have hfst : ContDiffAt ℂ ω (fun w : E3 × E3 => ((slChart x.1).symm w.1).val) v :=
      ContDiffAt.comp (f := Prod.fst) (g := fun u : E3 => ((slChart x.1).symm u).val) v h1 contDiffAt_fst
    have hsnd : ContDiffAt ℂ ω (fun w : E3 × E3 => ((slChart x.2).symm w.2).val) v :=
      ContDiffAt.comp (f := Prod.snd) (g := fun u : E3 => ((slChart x.2).symm u).val) v h2 contDiffAt_snd
    exact (slSelect_contDiff.contDiffAt.comp v
      (matConsMul contDiffAt_const (matConsMul hfst hsnd))).contDiffWithinAt
  contMDiff_inv := by
    intro g
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    change ContDiffWithinAt ℂ ω
      (fun v : E3 => slSelect ((g⁻¹)⁻¹.val * (((slChart g).symm v).val).adjugate)) _
      (slChart g g)
    exact (slSelect_contDiff.contDiffAt.comp _
      (matConsMul contDiffAt_const
        (matAdjContDiff (slChart_symm_contDiffAt g
          ((slChart g).map_source (mem_chart_source E3 g)))))).contDiffWithinAt

theorem slPath : PathConnectedSpace SL2C := by
  rw [pathConnectedSpace_iff_eq]
  refine ⟨1, eq_univ_of_forall fun A => ?_⟩
  change A ∈ Subgroup.pathComponentOne SL2C
  induction A using Matrix.SL2.transvection_induction with
  | htransvec i j hij c =>
    have h : Continuous (Matrix.SpecialLinearGroup.transvection hij : ℂ → SL2C) := by
      apply slInducing.continuous_iff.mpr
      simp only [Function.comp_def, Matrix.SpecialLinearGroup.transvection_coe]
      refine continuous_const.add (continuous_pi fun k => continuous_pi fun l => ?_)
      simp only [Matrix.single_apply]
      split_ifs <;> fun_prop
    change Joined 1 (Matrix.SpecialLinearGroup.transvection hij c)
    simpa using (Joined.map (PathConnectedSpace.joined (0 : ℂ) c) h)
  | hmul A B hA hB => exact (Subgroup.pathComponentOne SL2C).mul_mem hA hB

theorem slNormalSolvable (N : Subgroup SL2C) (hN : N.Normal)
    (hc : IsConnected (N : Set SL2C)) (hs : Group.IsSolvable N) : N = ⊥ := by
  let Z := Subgroup.center SL2C
  let π := QuotientGroup.mk' Z
  have hπ := QuotientGroup.mk'_surjective Z
  have hf : ∃ a : ℂ, a ≠ 0 ∧ a ^ 2 ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  letI : IsSimpleGroup (SL2C ⧸ Z) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hf
  letI : Group.IsPerfect (SL2C ⧸ Z) := ⟨SL2Simple.PSL_commutator_eq_top hf⟩
  have hm : N.map π = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map π) (hN.map π hπ) with h | h
    · exact h
    · exfalso
      apply Group.IsPerfect.not_isSolvable (SL2C ⧸ Z)
      exact Group.isSolvable_of_surjective (f := π.comp N.subtype) (MonoidHom.range_eq_top.mp (by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
        exact h))
  have hle : N ≤ Z := by
    intro A hA
    have hh : π A ∈ N.map π := ⟨A, hA, rfl⟩
    rw [hm, Subgroup.mem_bot] at hh
    exact (QuotientGroup.eq_one_iff A).mp hh
  letI : Finite Z := Finite.of_injective
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := ℂ) (0 : Fin 2))
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := ℂ) (0 : Fin 2)).injective
  have hfin : (N : Set SL2C).Finite := (Set.toFinite (Z : Set SL2C)).subset hle
  letI : T1Space SL2C := inferInstanceAs (T1Space {A : Mat2 // A.det = 1})
  have hsub : (N : Set SL2C).Subsingleton := by
    by_contra! h
    exact (hc.isPreconnected.infinite_of_nontrivial h).not_finite hfin
  exact bot_unique fun A hA => Subgroup.mem_bot.mpr (hsub hA N.one_mem)

abbrev Coords := MatrixCoordinates 2 → ℂ

def slCoords (g : SL2C) : Coords :=
  matrixAndInverse (Matrix.SpecialLinearGroup.toGL g)

theorem slCoords_false (g : SL2C) (i j : Fin 2) : slCoords g (false, i, j) = g.val i j := rfl

theorem slCoords_true (g : SL2C) (i j : Fin 2) : slCoords g (true, i, j) = g.val.adjugate i j := by
  change (Matrix.SpecialLinearGroup.toGL g)⁻¹ i j = _
  rw [← map_inv]
  rfl

def coordMatrix (z : Coords) : Mat2 := fun i j => z (false, i, j)

theorem slCoords_continuous : Continuous slCoords := by
  apply continuous_pi
  rintro ⟨b, i, j⟩
  cases b
  · simp only [slCoords_false]
    exact (slVal_continuous.matrix_elem i) j
  · simp only [slCoords_true]
    exact (slVal_continuous.matrix_adjugate.matrix_elem i) j

theorem slCoords_embedding : IsEmbedding slCoords := by
  have hp : Continuous coordMatrix := continuous_pi fun i => continuous_pi fun j => continuous_apply (false, i, j)
  have h : IsInducing (coordMatrix ∘ slCoords) := slInducing
  have hi : Function.Injective (coordMatrix ∘ slCoords) := Subtype.val_injective
  exact ⟨IsInducing.of_comp slCoords_continuous hp h, hi.of_comp⟩

theorem slCoords_chart_contDiffAt (g : SL2C) {v : E3} (hv : v ∈ (slChart g).target) :
    ContDiffAt ℂ ω (slCoords ∘ (slChart g).symm) v := by
  have h := slChart_symm_contDiffAt g hv
  apply contDiffAt_pi.mpr
  rintro ⟨b, i, j⟩
  cases b
  · exact contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
  · simp only [Function.comp_apply, slCoords_true]
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (matAdjContDiff h) i) j

theorem slCoords_smooth : ContMDiff 𝓘(ℂ, E3) 𝓘(ℂ, Coords) ω slCoords := by
  intro g
  rw [contMDiffAt_iff]
  refine ⟨slCoords_continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℂ ω (slCoords ∘ (slChart g).symm) _ (slChart g g)
  exact (slCoords_chart_contDiffAt g ((slChart g).map_source (mem_chart_source E3 g))).contDiffWithinAt

theorem slCoords_immersion (g : SL2C) :
    Function.Injective (mfderiv 𝓘(ℂ, E3) 𝓘(ℂ, Coords) slCoords g) := by
  let R : Coords → E3 := fun z => slSelect (g⁻¹.val * coordMatrix z)
  have hR' : ContDiffAt ℂ ω R (slCoords g) := by
    apply slSelect_contDiff.contDiffAt.comp _
    apply matConsMul contDiffAt_const
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiff_apply ℂ ℂ (false, i, j)).contDiffAt
  have hR : MDifferentiableAt 𝓘(ℂ, Coords) 𝓘(ℂ, E3) R (slCoords g) :=
    hR'.differentiableAt (by simp) |>.mdifferentiableAt
  have hc : R ∘ slCoords = slChart g := rfl
  have hd := mfderiv_comp g hR (slCoords_smooth.contMDiffAt.mdifferentiableAt (by simp) :
    MDifferentiableAt 𝓘(ℂ, E3) 𝓘(ℂ, Coords) slCoords g)
  rw [hc] at hd
  have hi := (mdifferentiable_chart (I := 𝓘(ℂ, E3)) g).mfderiv_injective
    (mem_chart_source E3 g)
  change Function.Injective (mfderiv 𝓘(ℂ, E3) 𝓘(ℂ, E3) (slChart g) g) at hi
  rw [hd] at hi
  intro a b hab
  apply hi
  exact congrArg (mfderiv 𝓘(ℂ, Coords) 𝓘(ℂ, E3) R (slCoords g)) hab

abbrev EqPoly := MvPolynomial (MatrixCoordinates 2) ℂ

def detEquation : EqPoly :=
  MvPolynomial.X (false, 0, 0) * MvPolynomial.X (false, 1, 1) -
    MvPolynomial.X (false, 0, 1) * MvPolynomial.X (false, 1, 0) - 1

def inverseEquation (ij : Fin 2 × Fin 2) : EqPoly :=
  MvPolynomial.X (true, ij.1, ij.2) -
    (!![MvPolynomial.X (false, 1, 1), -MvPolynomial.X (false, 0, 1);
        -MvPolynomial.X (false, 1, 0), MvPolynomial.X (false, 0, 0)] : Matrix (Fin 2) (Fin 2) EqPoly) ij.1 ij.2

def slEquations : Set EqPoly := insert detEquation (range inverseEquation)

theorem eval_detEquation (z : Coords) :
    MvPolynomial.eval z detEquation = (coordMatrix z).det - 1 := by
  simp [detEquation, Matrix.det_fin_two, coordMatrix]

theorem eval_inverseEquation (z : Coords) (i j : Fin 2) :
    MvPolynomial.eval z (inverseEquation (i, j)) = z (true, i, j) - (coordMatrix z).adjugate i j := by
  fin_cases i <;> fin_cases j <;> simp [inverseEquation, Matrix.adjugate_fin_two, coordMatrix]

theorem slCoords_range : range slCoords = {z | ∀ P ∈ slEquations, MvPolynomial.eval z P = 0} := by
  ext z
  change z ∈ range slCoords ↔ ∀ P ∈ slEquations, MvPolynomial.eval z P = 0
  constructor
  · rintro ⟨g, rfl⟩ P hP
    have hc : coordMatrix (slCoords g) = g.val := rfl
    rcases hP with hP | ⟨⟨i, j⟩, hP⟩
    · rw [hP, eval_detEquation, hc, g.prop, sub_self]
    · rw [← hP, eval_inverseEquation, hc, slCoords_true, sub_self]
  · intro hz
    have hd := hz detEquation (mem_insert _ _)
    rw [eval_detEquation, sub_eq_zero] at hd
    refine ⟨⟨coordMatrix z, hd⟩, ?_⟩
    funext k
    rcases k with ⟨b, i, j⟩
    cases b
    · rfl
    · have hi := hz (inverseEquation (i, j)) (mem_insert_of_mem _ (mem_range_self _))
      rw [eval_inverseEquation, sub_eq_zero] at hi
      exact hi.symm

theorem slSemisimple : IsSemisimpleAlgebraicGroup 3 SL2C := by
  letI := slPath
  refine ⟨inferInstance, fun N hN _ => slNormalSolvable N hN, ?_⟩
  exact ⟨2, Matrix.SpecialLinearGroup.toGL, slCoords_embedding, slCoords_smooth,
    slCoords_immersion, slEquations, slCoords_range⟩

local instance : MulAction SL2C Punctured where
  smul g z := ⟨g • puncture z, by
    intro h
    have hz := congrArg (fun v : E => g⁻¹ • v) h
    exact z.2 (by simpa [smul_smul, puncture] using hz)⟩
  one_smul z := Subtype.ext (one_smul SL2C (puncture z))
  mul_smul g h z := Subtype.ext (mul_smul g h (puncture z))

theorem puncture_sl_smul (g : SL2C) (z : Punctured) :
    puncture (g • z) = g.val *ᵥ puncture z := rfl

theorem sl_deck_comm (g : SL2C) (k : Deck) (z : Punctured) :
    g • (k • z) = k • (g • z) := by
  apply Subtype.ext
  change g.val *ᵥ (scale k • puncture z) = scale k • (g.val *ᵥ puncture z)
  simp only [scale_csmul, Matrix.mulVec_smul]

theorem sl_puncture_continuous : Continuous (fun x : SL2C × Punctured => x.1 • x.2) := by
  apply puncture_open.isInducing.continuous_iff.mpr
  exact (slVal_continuous.comp continuous_fst).matrix_mulVec
    (puncture_open.continuous.comp continuous_snd)

def actHopf (g : SL2C) (x : Hopf) : Hopf :=
  Quotient.map (g • ·) (fun a b hab => by
    obtain ⟨k, hk⟩ := project_cover.apply_eq_iff_mem_orbit.mp
      (show project a = project b from Quotient.sound hab)
    apply Quotient.exact
    apply project_cover.apply_eq_iff_mem_orbit.mpr
    exact ⟨k, (sl_deck_comm g k b).symm.trans (congrArg (g • ·) hk)⟩) x

local instance : MulAction SL2C Hopf where
  smul := actHopf
  one_smul := by
    intro x
    obtain ⟨z, rfl⟩ := project_cover.surjective x
    exact congrArg project (one_smul SL2C z)
  mul_smul := by
    intro g h x
    obtain ⟨z, rfl⟩ := project_cover.surjective x
    exact congrArg project (mul_smul g h z)

theorem sl_project (g : SL2C) (z : Punctured) : g • project z = project (g • z) := rfl

theorem sl_hopf_continuous : Continuous (fun x : SL2C × Hopf => x.1 • x.2) := by
  have hp : IsOpenQuotientMap project := MulAction.isOpenQuotientMap_quotientMk
  have h := (IsOpenQuotientMap.id : IsOpenQuotientMap (id : SL2C → SL2C)).prodMap hp
  exact h.isQuotientMap.continuous_iff.mpr
    (project_cover.isCoveringMap.continuous.comp sl_puncture_continuous)

theorem sl_firstColumn (z : Punctured) : ∃ g : SL2C, g • (Pi.single 0 1 : E) = puncture z := by
  let v := puncture z
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro hz
      apply z.2
      funext i
      fin_cases i
      · exact h
      · exact hz
    refine ⟨⟨!![v 0, -(v 1)⁻¹; v 1, 0], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simp [h1]
    · change (!![v 0, -(v 1)⁻¹; v 1, 0] : Mat2) *ᵥ (Pi.single 0 1 : E) = v
      funext i
      fin_cases i <;> simp [Matrix.mulVec_single_one, Matrix.col]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simp [h]
    · change (!![v 0, 0; v 1, (v 0)⁻¹] : Mat2) *ᵥ (Pi.single 0 1 : E) = v
      funext i
      fin_cases i <;> simp [Matrix.mulVec_single_one, Matrix.col]

theorem sl_transitive (x y : Hopf) : ∃ g : SL2C, g • x = y := by
  obtain ⟨z, rfl⟩ := project_cover.surjective x
  obtain ⟨w, rfl⟩ := project_cover.surjective y
  obtain ⟨g, hg⟩ := sl_firstColumn z
  obtain ⟨h, hh⟩ := sl_firstColumn w
  refine ⟨h * g⁻¹, congrArg project (Subtype.ext ?_)⟩
  change (h * g⁻¹) • puncture z = puncture w
  rw [← hg, ← hh, mul_smul, inv_smul_smul]

theorem matMulVec_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → Mat2} {H : X → E} {x : X} (hF : ContDiffAt ℂ ω F x)
    (hH : ContDiffAt ℂ ω H x) :
    ContDiffAt ℂ ω (fun y => F y *ᵥ H y) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.mp ((contDiffAt_pi.mp hF) i)) j).mul (contDiffAt_pi.mp hH j)

set_option maxHeartbeats 1000000 in
theorem sl_action_smooth : ContMDiff (𝓘(ℂ, E3).prod 𝓘(ℂ, E))
    𝓘(ℂ, E) ω (fun x : SL2C × Hopf => x.1 • x.2) := by
  intro x
  rw [contMDiffAt_iff, extChartAt_prod]
  refine ⟨sl_hopf_continuous.continuousAt, ?_⟩
  let y := x.1 • x.2
  let v : E3 × E := (slChart x.1 x.1, hopfChart x.2 x.2)
  let s : E3 × E → SL2C := fun w => (slChart x.1).symm w.1
  let t : E3 × E → Punctured := fun w => liftPuncture.symm w.2
  let b : E3 × E → Punctured := fun w => s w • t w
  let p : E3 × E → Hopf := fun w => s w • (hopfChart x.2).symm w.2
  have hx1 : x.1 ∈ (slChart x.1).source := mem_chart_source E3 x.1
  have hx2 : x.2 ∈ (hopfChart x.2).source := mem_chart_source E x.2
  have hv1 := (slChart x.1).map_source hx1
  have hv2 := (hopfChart x.2).map_source hx2
  have hfst : ContinuousAt (Prod.fst : E3 × E → E3) v := continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : E3 × E → E) v := continuous_snd.continuousAt
  have hs : ContinuousAt s v := ContinuousAt.comp (f := Prod.fst) ((slChart x.1).symm.continuousAt hv1) hfst
  have ht : ContinuousAt t v := ContinuousAt.comp (f := Prod.snd) (liftPuncture.symm.continuousAt (liftPuncture_symm_mem hv2)) hsnd
  have hb : ContinuousAt b v :=
    ContinuousAt.comp (f := fun w : E3 × E => (s w, t w))
      sl_puncture_continuous.continuousAt (hs.prodMk ht)
  have hp : ContinuousAt p v :=
    ContinuousAt.comp (f := fun w : E3 × E => (s w, (hopfChart x.2).symm w.2))
      sl_hopf_continuous.continuousAt (hs.prodMk
      (ContinuousAt.comp (f := Prod.snd) ((hopfChart x.2).symm.continuousAt hv2) hsnd))
  have hpv : p v = y := by
    change (slChart x.1).symm (slChart x.1 x.1) • (hopfChart x.2).symm (hopfChart x.2 x.2) = _
    rw [(slChart x.1).left_inv hx1, (hopfChart x.2).left_inv hx2]
  have hy : y ∈ (hopfChart y).source := mem_chart_source E y
  have hm : p v ∈ (hopfChart y).source := hpv.symm ▸ hy
  have hl : ContinuousAt (liftAt y ∘ p) v :=
    ContinuousAt.comp (f := p) ((liftAt y).continuousAt (hopfChart_source y ▸ hm)) hp
  obtain ⟨k, hk⟩ := eventually_deck hl hb (by
    filter_upwards [hp ((hopfChart y).open_source.mem_nhds hm)] with w hw
    change project (liftAt y (p w)) = project (b w)
    rw [project_liftAt hw]
    change s w • (hopfChart x.2).symm w.2 = _
    rw [hopfChart_symm, sl_project])
  change ContDiffWithinAt ℂ ω ((hopfChart y) ∘ p) _ v
  have hEq : (hopfChart y) ∘ p =ᶠ[𝓝 v] fun w : E3 × E =>
      scaleLinear k ((s w).val *ᵥ w.2) := by
    have htarget : liftPuncture.target ∈ 𝓝 (v.2) :=
      liftPuncture.open_target.mem_nhds (liftPuncture_symm_mem hv2)
    filter_upwards [hk, hsnd htarget] with w hw hwt
    have htw : puncture (t w) = w.2 := liftPuncture.right_inv hwt
    change hopfChart y (p w) = _
    rw [hopfChart_apply]
    change liftAt y (p w) = k • b w at hw
    rw [hw, puncture_smul, scale_csmul, scaleLinear_apply]
    change (scale k : ℂ) • ((s w).val *ᵥ puncture (t w)) = _
    rw [htw]
  have hsf : ContDiffAt ℂ ω (fun w : E3 × E => (s w).val) v :=
    ContDiffAt.comp (f := Prod.fst) (g := fun u : E3 => ((slChart x.1).symm u).val) v
      (slChart_symm_contDiffAt x.1 hv1) contDiffAt_fst
  exact (((scaleLinear k).contDiff.contDiffAt.comp v
    (matMulVec_smooth hsf contDiffAt_snd)).congr_of_eventuallyEq hEq).contDiffWithinAt

universe u v

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace F X]

def liftedChart (a : ULift.{u} X) : OpenPartialHomeomorph (ULift.{u} X) F :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans (chartAt F a.down)

theorem liftedChart_source (a : ULift.{u} X) :
    (liftedChart (F := F) a).source = ULift.down ⁻¹' (chartAt F a.down).source := by
  simp [liftedChart, OpenPartialHomeomorph.trans_source] <;> rfl

theorem liftedChart_target (a : ULift.{u} X) :
    (liftedChart (F := F) a).target = (chartAt F a.down).target := by
  simp [liftedChart, OpenPartialHomeomorph.trans_target]

local instance : ChartedSpace F (ULift.{u} X) where
  atlas := range (liftedChart (F := F))
  chartAt := liftedChart
  mem_chart_source a := by
    rw [liftedChart_source]
    exact mem_chart_source F a.down
  chart_mem_atlas a := mem_range_self a

local instance [IsManifold 𝓘(ℂ, F) ω X] : IsManifold 𝓘(ℂ, F) ω (ULift.{u} X) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  have h := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ω) a.down)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ω) b.down)
  have hh := h.1
  simp only [mfld_simps, OpenPartialHomeomorph.trans_source, liftedChart_target,
    liftedChart_source] at hh ⊢
  change ContDiffOn ℂ ω (fun z => chartAt F b.down ((chartAt F a.down).symm z))
    ((chartAt F a.down).target ∩ (chartAt F a.down).symm ⁻¹' (chartAt F b.down).source)
  simpa only [contDiffPregroupoid, mfld_simps, Function.comp_def] using hh

theorem liftDown_smooth : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (ULift.down : ULift.{u} X → X) := by
  intro a
  rw [contMDiffAt_iff]
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  let e := chartAt F a.down
  have ha : a.down ∈ e.source := mem_chart_source F a.down
  change ContDiffWithinAt ℂ ω (e ∘ e.symm) _ (e a.down)
  refine contDiff_id.contDiffAt.congr_of_eventuallyEq ?_ |>.contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds (e.map_source ha)] with z hz
  exact e.right_inv hz

theorem liftUp_smooth : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (ULift.up : X → ULift.{u} X) := by
  intro a
  rw [contMDiffAt_iff]
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  let e := chartAt F a
  have ha : a ∈ e.source := mem_chart_source F a
  change ContDiffWithinAt ℂ ω (e ∘ e.symm) _ (e a)
  refine contDiff_id.contDiffAt.congr_of_eventuallyEq ?_ |>.contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds (e.map_source ha)] with z hz
  exact e.right_inv hz

theorem liftDown_immersion {a : ULift.{u} X} :
    Function.Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) ULift.down a) := by
  have hd := mfderiv_comp a
    ((liftUp_smooth (F := F) (X := X)).contMDiffAt.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) (ULift.up : X → ULift.{u} X) a.down)
    ((liftDown_smooth (F := F) (X := X)).contMDiffAt.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) ULift.down a)
  change mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) id a = _ at hd
  rw [mfderiv_id] at hd
  intro v w hw
  have hl : (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) ULift.up a.down)
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) ULift.down a v) = v :=
    (congrArg (fun L : F →L[ℂ] F => L v) hd).symm
  have hr : (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) ULift.up a.down)
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) ULift.down a w) = w :=
    (congrArg (fun L : F →L[ℂ] F => L w) hd).symm
  rw [← hl, ← hr, hw]

local instance : LieGroup 𝓘(ℂ, E3) ω (ULift.{u} SL2C) := by
  have hup : ContMDiff 𝓘(ℂ, E3) 𝓘(ℂ, E3) ω (ULift.up : SL2C → ULift.{u} SL2C) :=
    liftUp_smooth
  have hdown : ContMDiff 𝓘(ℂ, E3) 𝓘(ℂ, E3) ω (ULift.down : ULift.{u} SL2C → SL2C) :=
    liftDown_smooth
  have hmul := contMDiff_mul 𝓘(ℂ, E3) ω (G := SL2C)
  have hinv := contMDiff_inv 𝓘(ℂ, E3) ω (G := SL2C)
  exact {
    contMDiff_mul := hup.comp (hmul.comp (hdown.prodMap hdown))
    contMDiff_inv := hup.comp (hinv.comp hdown) }

def slLiftRep : ULift.{u} SL2C →* GL (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.toGL.comp MulEquiv.ulift.toMonoidHom

theorem slLift_semisimple : IsSemisimpleAlgebraicGroup 3 (ULift.{u} SL2C) := by
  letI := slPath
  refine ⟨(Homeomorph.ulift.symm : SL2C ≃ₜ ULift.{u} SL2C).connectedSpace_iff.mp inferInstance, ?_, ?_⟩
  · intro N hN _ hc hs
    let e : ULift.{u} SL2C ≃* SL2C := MulEquiv.ulift
    let f := e.toMonoidHom
    have hh : IsConnected (N.map f : Set SL2C) := hc.image _ continuous_uliftDown.continuousOn
    have hsol : Group.IsSolvable (N.map f) :=
      Group.isSolvable_of_surjective (f.subgroupMap_surjective N)
    exact (Subgroup.map_eq_bot_iff_of_injective N e.injective).mp
      (slNormalSolvable (N.map f) (hN.map f e.surjective) hh hsol)
  · refine ⟨2, slLiftRep, ?_⟩
    change IsEmbedding (slCoords ∘ ULift.down) ∧ _ ∧ _ ∧ _
    refine ⟨slCoords_embedding.comp Homeomorph.ulift.isEmbedding,
      slCoords_smooth.comp liftDown_smooth, ?_, slEquations, ?_⟩
    · intro a
      change Function.Injective (mfderiv 𝓘(ℂ, E3) 𝓘(ℂ, Coords) (slCoords ∘ ULift.down) a)
      rw [mfderiv_comp a (slCoords_smooth.contMDiffAt.mdifferentiableAt (by simp))
        (liftDown_smooth.contMDiffAt.mdifferentiableAt (by simp))]
      exact (slCoords_immersion a.down).comp liftDown_immersion
    · change range (slCoords ∘ ULift.down) = _
      have hd : range (ULift.down : ULift.{u} SL2C → SL2C) = univ :=
        ULift.down_surjective.range_eq
      rw [range_comp, hd, image_univ]
      exact slCoords_range

local instance : MulAction (ULift.{u} SL2C) (ULift.{v} Hopf) where
  smul g x := ULift.up (g.down • x.down)
  one_smul x := ULift.ext _ _ (one_smul SL2C x.down)
  mul_smul g h x := ULift.ext _ _ (mul_smul g.down h.down x.down)

theorem slLift_smooth : ContMDiff (𝓘(ℂ, E3).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ω
    (fun x : ULift.{u} SL2C × ULift.{v} Hopf => x.1 • x.2) :=
  liftUp_smooth.comp (sl_action_smooth.comp (liftDown_smooth.prodMap liftDown_smooth))

theorem slLift_transitive (a b : ULift.{v} Hopf) : ∃ g : ULift.{u} SL2C, g • a = b := by
  obtain ⟨g, hg⟩ := sl_transitive a.down b.down
  exact ⟨ULift.up g, ULift.ext _ _ hg⟩

theorem hopfLift_nonvanishing : ¬ DolbeaultVanishes (M := ULift.{v} Hopf) (n := 2) 0 1 := by
  intro h
  let α : Form (ULift.{v} Hopf) 2 1 := hopfForm ∘ ULift.down
  have hin {k : ℕ} (β : Form (ULift.{v} Hopf) 2 k) (a : Hopf) :
      inChart β (ULift.up a) = inChart (β ∘ ULift.up) a := rfl
  have htarget (a : Hopf) : (chartAt E (ULift.up a : ULift.{v} Hopf)).target =
      (chartAt E a).target := liftedChart_target _
  have hs : IsSmoothOfType 0 α := by
    refine ⟨fun x => hopfForm_smooth.1 x.down, ?_⟩
    rintro ⟨a⟩
    rw [htarget, hin]
    exact hopfForm_smooth.2 a
  have hc : IsDBarOf 0 α 0 := by
    rintro ⟨a⟩ z
    rw [htarget, hin, hin]
    exact hopfForm_closed a z
  obtain ⟨β, hsβ, heβ⟩ := h α hs hc
  apply hopf_noPrimitive
  refine ⟨β ∘ ULift.up, ⟨fun x => hsβ.1 (ULift.up x), ?_⟩, ?_⟩
  · intro a
    simpa only [htarget, hin] using hsβ.2 (ULift.up a)
  · intro a z hz
    have hh := heβ (ULift.up a) z
    rw [htarget, hin, hin] at hh
    exact hh hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207546.main) := by
  intro h
  apply hopfLift_nonvanishing
  exact h 3 2 (ULift SL2C) (ULift Hopf) slLift_semisimple slLift_smooth slLift_transitive 0 1 (by decide)
    (by decide) (by decide)

end
