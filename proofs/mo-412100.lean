import OMAStatements.S_mo_412100

/- Crux. For every z : Fin 2 → ℂ, v : Fin 2 → ℂ, and w : Fin 2 → ℂ,
let q(t) = 1 + t * conj(t) and let H(y) be the 1 by 1 matrix with entry
q(y 0) * q(y 1). Then the entry of chernCurvature H z v w equals
∑ a : Fin 2, (conj(v a) * w a - conj(w a) * v a) / q(z a)^2.
-/

open OMA.S_mo_412100 Set MeasureTheory Filter Bornology
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise Topology OnePoint

namespace OMA.Mo412100

universe u

noncomputable section

private abbrev Coord := ComplexCoordinates 2

private def q (z : ℂ) : ℂ := 1 + z * star z

private lemma q_real (z : ℂ) : q z = ((1 + Complex.normSq z : ℝ) : ℂ) := by
  simp only [q, Complex.star_def, Complex.mul_conj, Complex.ofReal_add, Complex.ofReal_one]

private lemma q_ne (z : ℂ) : q z ≠ 0 := by
  rw [q_real, Complex.ofReal_ne_zero]
  linarith [Complex.normSq_nonneg z]

private def scalarMatrix (c : ℂ) : FrameMatrix 1 := fun _ _ => c

private def scalarCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ] :
    ℂ →L[𝕜] FrameMatrix 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id 𝕜 ℂ

private lemma scalar_mul (a b : ℂ) :
    scalarMatrix a * scalarMatrix b = scalarMatrix (a * b) := by
  ext i j
  simp [Matrix.mul_apply, scalarMatrix]

private lemma scalar_inv (a : ℂ) : (scalarMatrix a)⁻¹ = scalarMatrix a⁻¹ := by
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  simp [scalarMatrix, hij, Ring.inverse_eq_inv]

private def metricValue (z : Coord) : ℂ := q (z 0) * q (z 1)

private def metric (z : Coord) : FrameMatrix 1 := scalarMatrix (metricValue z)

private def coordCLM (a : Fin 2) : Coord →L[ℝ] ℂ := ContinuousLinearMap.proj a

private def starCoordCLM (a : Fin 2) : Coord →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (coordCLM a)

private def qD (a : Fin 2) (z : Coord) : Coord →L[ℝ] ℂ :=
  z a • starCoordCLM a + star (z a) • coordCLM a

private lemma qD_apply (a : Fin 2) (z v : Coord) :
    qD a z v = z a * star (v a) + star (z a) * v a := rfl

private lemma hasFDerivAt_q (a : Fin 2) (z : Coord) :
    HasFDerivAt (fun y : Coord => q (y a)) (qD a z) z := by
  exact ((coordCLM a).hasFDerivAt.mul (starCoordCLM a).hasFDerivAt).const_add 1

private def metricD (z : Coord) : Coord →L[ℝ] ℂ :=
  q (z 0) • qD 1 z + q (z 1) • qD 0 z

private lemma metricD_apply (z v : Coord) :
    metricD z v = q (z 0) * qD 1 z v + q (z 1) * qD 0 z v := rfl

private lemma hasFDerivAt_metric (z : Coord) :
    HasFDerivAt metric ((scalarCLM ℝ).comp (metricD z)) z :=
  (scalarCLM ℝ).hasFDerivAt.comp z ((hasFDerivAt_q 0 z).mul (hasFDerivAt_q 1 z))

private def connectionValue (z v : Coord) : ℂ :=
  star (z 0) / q (z 0) * v 0 + star (z 1) / q (z 1) * v 1

private lemma connection_formula (z v : Coord) :
    chernConnection metric z v = scalarMatrix (connectionValue z v) := by
  unfold chernConnection
  rw [(hasFDerivAt_metric z).fderiv]
  change (scalarMatrix (metricValue z))⁻¹ *
    scalarMatrix ((2 : ℂ)⁻¹ * (metricD z v - Complex.I * metricD z (Complex.I • v))) = _
  rw [scalar_inv, scalar_mul]
  congr 1
  simp only [metricValue, connectionValue, metricD_apply, qD_apply, Pi.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_I]
  field_simp [q_ne, Complex.I_sq]
  ring_nf
  simp [Complex.I_sq]
  ring

private def coeffD (a : Fin 2) (z : Coord) : Coord →L[ℝ] ℂ :=
  star (z a) • ((-ContinuousLinearMap.mulLeftRight ℝ ℂ (q (z a))⁻¹ (q (z a))⁻¹).comp (qD a z)) +
    (q (z a))⁻¹ • starCoordCLM a

private lemma hasFDerivAt_coeff (a : Fin 2) (z : Coord) :
    HasFDerivAt (fun y : Coord => star (y a) / q (y a)) (coeffD a z) z := by
  rw [show (fun y : Coord => star (y a) / q (y a)) =
    (⇑(starCoordCLM a) * (Inv.inv ∘ fun y => q (y a))) by ext y; exact div_eq_mul_inv _ _]
  exact
    (starCoordCLM a).hasFDerivAt.mul
      ((hasFDerivAt_inv' (𝕜 := ℝ) (q_ne (z a))).comp z (hasFDerivAt_q a z))

private lemma coeffD_apply (a : Fin 2) (z v : Coord) :
    coeffD a z v = (star (v a) - star (z a)^2 * v a) / q (z a)^2 := by
  change star (z a) * (-((q (z a))⁻¹ * qD a z v * (q (z a))⁻¹)) +
    (q (z a))⁻¹ * star (v a) = _
  rw [qD_apply]
  field_simp [q_ne]
  unfold q
  ring

private lemma fderiv_connection (z v w : Coord) :
    fderiv ℝ (fun y => chernConnection metric y w) z v =
      scalarMatrix (coeffD 0 z v * w 0 + coeffD 1 z v * w 1) := by
  simp_rw [connection_formula]
  have h := ((hasFDerivAt_coeff 0 z).mul_const (w 0)).add
    ((hasFDerivAt_coeff 1 z).mul_const (w 1))
  have hm := (scalarCLM ℝ).hasFDerivAt.comp z h
  change fderiv ℝ ((scalarCLM ℝ) ∘
    ((fun y => star (y 0) / q (y 0) * w 0) + fun y => star (y 1) / q (y 1) * w 1)) z v = _
  refine (congrArg (fun f : Coord →L[ℝ] FrameMatrix 1 => f v) hm.fderiv).trans ?_
  change scalarMatrix (w 0 * coeffD 0 z v + w 1 * coeffD 1 z v) = _
  rw [mul_comm (w 0), mul_comm (w 1)]

private lemma curvature_formula (z v w : Coord) :
    chernCurvature metric z v w = scalarMatrix
      (∑ a : Fin 2, (star (v a) * w a - star (w a) * v a) / q (z a)^2) := by
  unfold chernCurvature
  dsimp only
  rw [fderiv_connection, fderiv_connection, connection_formula, connection_formula,
    scalar_mul, scalar_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, scalarMatrix, Fin.sum_univ_two, coeffD_apply]
  ring

private def atlasCover {n k : ℕ} {X : Type*} [TopologicalSpace X]
    (A : ComplexAtlas n k X) : BundleCover A k where
  opens i := (A.chart i).source
  isOpen_opens i := (A.chart i).open_source
  covers := A.covers
  parent := id
  subordinate _ := Set.Subset.rfl

private def zeroBundle {n k : ℕ} {X : Type*} [TopologicalSpace X]
    (A : ComplexAtlas n k X) : HermitianBundle A 0 k where
  cover := atlasCover A
  changeFrame _ _ _ := 1
  holomorphic _ _ := differentiableOn_const _
  identity _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := by simp
  metric _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := Matrix.PosDef.one
  compatible _ _ _ _ _ := by simp

private lemma zero_integral {n k : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n k X} (hn : 2 ≤ n) (K : KahlerForm A) :
    curvatureIntegral hn K (zeroBundle A) = 0 := by
  unfold curvatureIntegral
  simp [traceWedgeCoefficient, Matrix.trace]

private abbrev Sphere := OnePoint ℂ

private def flip : Sphere → Sphere :=
  OnePoint.rec ((0 : ℂ) : Sphere) fun z => if z = 0 then (∞ : Sphere) else ((z⁻¹ : ℂ) : Sphere)

private lemma flip_coe (z : ℂ) :
    flip (z : Sphere) = if z = 0 then (∞ : Sphere) else ((z⁻¹ : ℂ) : Sphere) := rfl

private lemma flip_infty : flip (∞ : Sphere) = ↑(0 : ℂ) := rfl

private lemma flip_flip (p : Sphere) : flip (flip p) = p := by
  induction p using OnePoint.rec with
  | infty => simp [flip_infty, flip_coe]
  | coe z =>
    by_cases hz : z = 0
    · simp [hz, flip_infty, flip_coe]
    · simp [flip_coe, hz, inv_ne_zero hz]

private lemma continuous_flip : Continuous flip := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, flip_infty]
    have h := (OnePoint.continuous_coe.continuousAt (x := (0 : ℂ))).tendsto.comp
      (Filter.tendsto_inv₀_cobounded (α := ℂ))
    exact h.congr' <| (eventually_ne_cobounded (0 : ℂ)).mono fun z hz => by simp [flip_coe, hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      have h : Tendsto (fun t : ℂ => ((t⁻¹ : ℂ) : Sphere)) (𝓝[≠] 0) (𝓝 (∞ : Sphere)) :=
        OnePoint.tendsto_coe_infty.comp <| by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact Filter.tendsto_inv₀_nhdsNE_zero
      have hm : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ ({0} : Set ℂ)ᶜ := self_mem_nhdsWithin
      refine (h.congr' ?_).mono_right ?_
      · filter_upwards [hm] with t ht
        have ht' : t ≠ 0 := ht
        simp [flip_coe, ht']
      · rw [flip_coe, if_pos rfl]
    · have h : ContinuousAt (fun t : ℂ => ((t⁻¹ : ℂ) : Sphere)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      apply h.congr
      filter_upwards [compl_singleton_mem_nhds_iff.mpr hz] with t ht
      have ht' : t ≠ 0 := ht
      simp [flip_coe, ht']

private def flipHomeo : Sphere ≃ₜ Sphere where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  continuous_toFun := continuous_flip
  continuous_invFun := continuous_flip

private def affine : OpenPartialHomeomorph Sphere ℂ :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).toOpenPartialHomeomorph _ |>.symm

private lemma affine_target : affine.target = univ := by
  simp [affine]

private lemma affine_source : affine.source = {(∞ : Sphere)}ᶜ := by
  simp [affine, OnePoint.compl_infty]

private lemma affine_symm (z : ℂ) : affine.symm z = (z : Sphere) := by
  simp [affine]

private lemma affine_coe (z : ℂ) : affine (z : Sphere) = z := by
  have h := affine.right_inv (show z ∈ affine.target by simp [affine_target])
  simpa only [affine_symm] using h

private def sphereChart (b : Fin 2) : OpenPartialHomeomorph Sphere ℂ :=
  if b = 0 then affine else flipHomeo.transOpenPartialHomeomorph affine

private def switch (b : Fin 2) (p : Sphere) : Sphere := if b = 0 then p else flip p

private lemma sphereChart_apply (b : Fin 2) (p : Sphere) :
    sphereChart b p = affine (switch b p) := by
  by_cases h : b = 0 <;> simp [sphereChart, switch, h, flipHomeo]

private lemma sphereChart_symm (b : Fin 2) (z : ℂ) :
    (sphereChart b).symm z = switch b (z : Sphere) := by
  by_cases h : b = 0 <;> simp [sphereChart, switch, h, flipHomeo, affine_symm]

private lemma sphereChart_source (b : Fin 2) (p : Sphere) :
    p ∈ (sphereChart b).source ↔ switch b p ≠ (∞ : Sphere) := by
  by_cases h : b = 0 <;>
    simp [sphereChart, switch, h, flipHomeo, affine_source]

private lemma sphereChart_target (b : Fin 2) : (sphereChart b).target = univ := by
  by_cases h : b = 0 <;> simp [sphereChart, h, affine_target]

private lemma sphereChart_overlap (b c : Fin 2) (z : ℂ)
    (h : (sphereChart b).symm z ∈ (sphereChart c).source) :
    (b ≠ c → z ≠ 0) ∧
      sphereChart c ((sphereChart b).symm z) = if b = c then z else z⁻¹ := by
  rw [sphereChart_source, sphereChart_symm] at h
  have ha : ∀ t : ℂ, affine (↑t : Sphere) = t := affine_coe
  fin_cases b <;> fin_cases c <;>
    simp [switch, flip_coe, sphereChart_symm, sphereChart_apply, ha] at h ⊢ <;>
    first | simp [h, ha] | simpa only [← flip_coe, flip_flip, ha]

private abbrev Surface := ULift.{u} (Fin 2 → Sphere)

private def bits : Fin 4 ≃ (Fin 2 → Fin 2) :=
  finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm

private def chart (i : Fin 4) : OpenPartialHomeomorph Surface.{u} Coord :=
  Homeomorph.ulift.transOpenPartialHomeomorph
    (OpenPartialHomeomorph.pi fun a => sphereChart (bits i a))

private lemma chart_source (i : Fin 4) (p : Surface) :
    p ∈ (chart i).source ↔ ∀ a, p.down a ∈ (sphereChart (bits i a)).source := by
  change (∀ a ∈ univ, p.down a ∈ (sphereChart (bits i a)).source) ↔ _
  simp

private lemma chart_target (i : Fin 4) : (chart.{u} i).target = univ := by
  ext z
  change (∀ a ∈ univ, z a ∈ (sphereChart (bits i a)).target) ↔ _
  simp [sphereChart_target]

private def transition (i j : Fin 4) (z : Coord) : Coord :=
  fun a => if bits i a = bits j a then z a else (z a)⁻¹

private lemma transition_formula (i j : Fin 4) {z : Coord}
    (h : (chart.{u} i).symm z ∈ (chart.{u} j).source) :
    (∀ a, bits i a ≠ bits j a → z a ≠ 0) ∧ (chart.{u} j) ((chart.{u} i).symm z) = transition i j z := by
  have h' := (chart_source j _).1 h
  exact ⟨fun a => (sphereChart_overlap _ _ _ (h' a)).1,
    funext fun a => (sphereChart_overlap _ _ _ (h' a)).2⟩

private lemma isOpen_overlap (i j : Fin 4) :
    IsOpen ((chart.{u} i).target ∩ (chart.{u} i).symm ⁻¹' (chart.{u} j).source) :=
  (chart.{u} i).isOpen_inter_preimage_symm (chart.{u} j).open_source

private lemma transition_differentiable (i j : Fin 4) (z : Coord)
    (h : ∀ a, bits i a ≠ bits j a → z a ≠ 0) :
    DifferentiableAt ℂ (transition i j) z := by
  apply differentiableAt_pi.2
  intro a
  by_cases ha : bits i a = bits j a
  · simp only [transition, ha, if_true]
    fun_prop
  · simp only [transition, ha, if_false]
    exact (differentiableAt_inv (𝕜 := ℂ) (h a ha)).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) a z).differentiableAt

private def atlas : ComplexAtlas 2 4 Surface.{u} where
  chart := chart
  covers p := by
    classical
    let b : Fin 2 → Fin 2 := fun a => if p.down a = (∞ : Sphere) then 1 else 0
    refine ⟨bits.symm b, (chart_source _ _).2 fun a => ?_⟩
    rw [bits.apply_symm_apply, sphereChart_source]
    by_cases h : p.down a = (∞ : Sphere) <;> simp [b, h, switch, flip_infty]
  holomorphic i j := by
    intro z hz
    have h := transition_formula i j hz.2
    refine (transition_differentiable i j z h.1).differentiableWithinAt.congr ?_ h.2
    exact fun y hy => (transition_formula i j hy.2).2

private def weight (z : ℂ) : ℝ := ((1 + Complex.normSq z)^2)⁻¹

private lemma weight_pos (z : ℂ) : 0 < weight z := by
  have h := Complex.normSq_nonneg z
  unfold weight
  positivity

private lemma weight_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) weight := by
  have hn : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) Complex.normSq :=
    Complex.reCLM.contDiff.mul Complex.reCLM.contDiff |>.add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun z : ℂ => (1 + Complex.normSq z)^2) :=
    (contDiff_const.add hn).pow 2
  exact h.inv fun z => by have := Complex.normSq_nonneg z; positivity

private lemma weight_inv (z : ℂ) (hz : z ≠ 0) :
    weight z⁻¹ * Complex.normSq (-(z^2)⁻¹) = weight z := by
  have hp := Complex.normSq_pos.mpr hz
  have hq : 1 + Complex.normSq z ≠ 0 := by positivity
  have hi : 1 + (Complex.normSq z)⁻¹ ≠ 0 := by positivity
  simp only [weight, Complex.normSq_neg, Complex.normSq_inv, map_pow]
  field_simp [hp.ne', hq, hi]
  ring

private def area : ContinuousAlternatingMap ℝ ℂ ℝ (Fin 2) where
  toFun v := (v 0).re * (v 1).im - (v 0).im * (v 1).re
  cont := by fun_prop
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update, Complex.add_re, Complex.add_im] <;> ring
  map_update_smul' v i c x := by
    fin_cases i <;> simp [Function.update, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring
  map_eq_zero_of_eq' v i j he hij := by
    fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma area_apply (v : Fin 2 → ℂ) :
    area v = (star (v 0) * v 1).im := by
  change (v 0).re * (v 1).im - (v 0).im * (v 1).re = _
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma area_scale (c : ℂ) (v : Fin 2 → ℂ) :
    area (fun a => c * v a) = Complex.normSq c * area v := by
  rw [area_apply, area_apply]
  rw [star_mul', show star c * star (v 0) * (c * v 1) =
    c * star c * (star (v 0) * v 1) by ring]
  simp [Complex.mul_conj, Complex.mul_im]

private lemma area_I (z : ℂ) : area ![z, Complex.I * z] = Complex.normSq z := by
  rw [area_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show star z * (Complex.I * z) = z * star z * Complex.I by ring]
  simp [Complex.mul_conj, Complex.mul_im]

private def planeForm (z : ℂ) := weight z • area

private def factorForm (a : Fin 2) (z : Coord) : RealTwoForm 2 :=
  (planeForm (z a)).compContinuousLinearMap (coordCLM a)

private def localForm (z : Coord) : RealTwoForm 2 := factorForm 0 z + factorForm 1 z

private lemma planeForm_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) planeForm :=
  weight_smooth.smul contDiff_const

private lemma factorForm_smooth (a : Fin 2) : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (factorForm a) := by
  let C : (ℂ [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] RealTwoForm 2 :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (coordCLM a)
  exact C.contDiff.comp
    (planeForm_smooth.comp (coordCLM a).contDiff)

private lemma factorForm_closed (a : Fin 2) (z : Coord) : extDeriv (factorForm a) z = 0 := by
  have hdim : extDeriv planeForm (coordCLM a z) = 0 := by
    ext v
    apply (extDeriv planeForm (z a)).toAlternatingMap.map_linearDependent v
    intro hv
    have hc := hv.fintype_card_le_finrank
    norm_num [Complex.finrank_real_complex] at hc
  have h := extDeriv_pullback (x := z) («ω» := planeForm) (f := coordCLM a)
      (planeForm_smooth.differentiable (by simp) _)
      ((coordCLM a).contDiff.contDiffAt (n := 2)) (by simp)
  simp only [(coordCLM a).fderiv, hdim] at h
  rw [show factorForm a = (fun z => (planeForm (coordCLM a z)).compContinuousLinearMap (coordCLM a)) from rfl, h]
  ext v
  rfl

private lemma factorForm_apply (a : Fin 2) (z : Coord) (v : Fin 2 → Coord) :
    factorForm a z v = weight (z a) * area (fun t => v t a) := rfl

private def transitionD (i j : Fin 4) (z : Coord) (a : Fin 2) : Coord →L[ℂ] ℂ :=
  if bits i a = bits j a then ContinuousLinearMap.proj a else
    (ContinuousLinearMap.toSpanSingleton ℂ (-(z a ^ 2)⁻¹)).comp (ContinuousLinearMap.proj a)

private lemma transition_derivative (i j : Fin 4) (z : Coord)
    (h : ∀ a, bits i a ≠ bits j a → z a ≠ 0) :
    HasFDerivAt (transition i j) (ContinuousLinearMap.pi (transitionD i j z)) z := by
  apply hasFDerivAt_pi.2
  intro a
  by_cases ha : bits i a = bits j a
  · simp only [transition, transitionD, ha, if_true]
    exact (hasFDerivAt_apply (𝕜 := ℂ) a z)
  · simp only [transition, transitionD, ha, if_false]
    exact (hasFDerivAt_inv (h a ha)).comp z (hasFDerivAt_apply (𝕜 := ℂ) a z)

private lemma chart_derivative (i j : Fin 4) (z : Coord)
    (hz : (chart.{u} i).symm z ∈ (chart.{u} j).source) (v : Coord) (a : Fin 2) :
    fderiv ℝ ((chart.{u} j) ∘ (chart.{u} i).symm) z v a =
      if bits i a = bits j a then v a else (-(z a ^ 2)⁻¹) * v a := by
  have h := transition_formula i j hz
  have he : (chart.{u} j) ∘ (chart.{u} i).symm =ᶠ[𝓝 z] transition i j := by
    filter_upwards [(isOpen_overlap.{u} i j).mem_nhds (show z ∈
      (chart.{u} i).target ∩ (chart.{u} i).symm ⁻¹' (chart.{u} j).source from
        ⟨by simp [chart_target], hz⟩)] with y hy
    exact (transition_formula i j hy.2).2
  have hd := ((transition_derivative i j z h.1).restrictScalars ℝ).congr_of_eventuallyEq he
  rw [hd.fderiv]
  by_cases ha : bits i a = bits j a <;>
    simp [transitionD, ContinuousLinearMap.toSpanSingleton_apply, ha, mul_comm]

private lemma localForm_compatible (i j : Fin 4) (z : Coord)
    (h : (chart.{u} i).symm z ∈ (chart.{u} j).source) (v : Fin 2 → Coord) :
    localForm z v = localForm (chart.{u} j ((chart.{u} i).symm z))
      (fun t => fderiv ℝ ((chart.{u} j) ∘ (chart.{u} i).symm) z (v t)) := by
  have aux (a : Fin 2) : factorForm a z v = factorForm a (chart.{u} j ((chart.{u} i).symm z))
      (fun t => fderiv ℝ ((chart.{u} j) ∘ (chart.{u} i).symm) z (v t)) := by
    have ht := transition_formula i j h
    simp only [factorForm_apply, ht.2, chart_derivative i j z h]
    by_cases ha : bits i a = bits j a
    · simp [transition, ha]
    · simp only [transition, ha, if_false, area_scale]
      rw [← mul_assoc, weight_inv _ (ht.1 a ha)]
  exact congrArg₂ (· + ·) (aux 0) (aux 1)

private def kahler : KahlerForm atlas.{u} where
  form _ := localForm
  smooth _ := ((factorForm_smooth 0).add (factorForm_smooth 1)).contDiffOn
  compatible i j z _ hz v := localForm_compatible i j z hz v
  closed _ z _ := by
    unfold localForm
    rw [extDeriv_fun_add ((factorForm_smooth 0).differentiable (by simp) z)
      ((factorForm_smooth 1).differentiable (by simp) z), factorForm_closed, factorForm_closed, add_zero]
  invariant _ _ _ v := by
    simp only [localForm, ContinuousAlternatingMap.add_apply, factorForm_apply, Pi.smul_apply,
      smul_eq_mul, area_scale]
    simp
  positive _ z _ v hv := by
    simp only [localForm, ContinuousAlternatingMap.add_apply, factorForm_apply]
    have h (a : Fin 2) : (fun t => (![v, Complex.I • v] : Fin 2 → Coord) t a) =
        ![v a, Complex.I * v a] := by
      ext t
      fin_cases t <;> rfl
    simp only [h, area_I]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun he => hv <| funext fun a => by fin_cases a <;> assumption
      exact add_pos_of_nonneg_of_pos (mul_nonneg (weight_pos _).le (Complex.normSq_nonneg _))
        (mul_pos (weight_pos _) (Complex.normSq_pos.mpr h1))
    · exact add_pos_of_pos_of_nonneg (mul_pos (weight_pos _) (Complex.normSq_pos.mpr h0))
        (mul_nonneg (weight_pos _).le (Complex.normSq_nonneg _))

private lemma bounded_sphere (p : Sphere) :
    ∃ b : Fin 2, p ∈ (sphereChart b).source ∧ ‖sphereChart b p‖ < 2 := by
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨1, (sphereChart_source _ _).2 ?_, ?_⟩
    · simp [switch, flip_infty]
    · simp [sphereChart_apply, switch, flip_infty, affine_coe]
  | coe z =>
    by_cases h : ‖z‖ < 2
    · refine ⟨0, (sphereChart_source _ _).2 ?_, ?_⟩
      · simp [switch]
      · simpa [sphereChart_apply, switch, affine_coe] using h
    · have hz : z ≠ 0 := by rintro rfl; simp at h
      refine ⟨1, (sphereChart_source _ _).2 ?_, ?_⟩
      · simp [switch, flip_coe, hz]
      · simp only [sphereChart_apply, switch, show (1 : Fin 2) ≠ 0 by decide, if_false, flip_coe, hz, affine_coe,
          norm_inv]
        calc
          ‖z‖⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_of_not_gt h)
          _ < 2 := by norm_num

private def boundedCover : BundleCover atlas.{u} 4 where
  opens i := (chart i).source ∩ chart i ⁻¹' Metric.ball 0 2
  isOpen_opens i := (chart i).isOpen_inter_preimage Metric.isOpen_ball
  covers p := by
    choose b hb using fun a : Fin 2 => bounded_sphere (p.down a)
    refine ⟨bits.symm b, (chart_source _ _).2 ?_, ?_⟩
    · intro a
      simpa only [bits.apply_symm_apply] using (hb a).1
    · change chart (bits.symm b) p ∈ Metric.ball 0 2
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
      intro a
      change ‖sphereChart (bits (bits.symm b) a) (p.down a)‖ < 2
      rw [bits.apply_symm_apply]
      exact (hb a).2
  parent := id
  subordinate _ := fun _ h => h.1

private lemma chart_at_point (i j : Fin 4) (p : Surface)
    (hi : p ∈ (chart i).source) (hj : p ∈ (chart j).source) :
    (∀ a, bits i a ≠ bits j a → chart i p a ≠ 0) ∧
      chart j p = transition i j (chart i p) := by
  have hinv := (chart i).left_inv hi
  have h := transition_formula i j (z := chart i p) (by rwa [hinv])
  simpa only [hinv] using h

private def frameFactor (b c : Fin 2) (z : ℂ) : ℂ := if b = c then 1 else z

private def frameValue (i j : Fin 4) (z : Coord) : ℂ :=
  frameFactor (bits i 0) (bits j 0) (z 0) * frameFactor (bits i 1) (bits j 1) (z 1)

private lemma frameValue_diff (i j : Fin 4) : Differentiable ℂ (frameValue i j) := by
  unfold frameValue frameFactor
  split_ifs <;> fun_prop

private lemma frameFactor_cocycle (b c d : Fin 2) (z : ℂ) (h : b ≠ c → z ≠ 0) :
    frameFactor c d (if b = c then z else z⁻¹) * frameFactor b c z = frameFactor b d z := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [frameFactor]

private lemma frameValue_cocycle (i j l : Fin 4) (p : Surface)
    (hi : p ∈ (chart i).source) (hj : p ∈ (chart j).source) :
    frameValue j l (chart j p) * frameValue i j (chart i p) = frameValue i l (chart i p) := by
  have h := chart_at_point i j p hi hj
  rw [h.2]
  unfold frameValue
  rw [mul_mul_mul_comm]
  exact congrArg₂ (· * ·) (frameFactor_cocycle _ _ _ _ (h.1 0)) (frameFactor_cocycle _ _ _ _ (h.1 1))

private lemma q_inv (z : ℂ) (hz : z ≠ 0) : star z * q z⁻¹ * z = q z := by
  rw [show star z * q z⁻¹ * z = (z * star z) * q z⁻¹ by ring]
  simp only [q_real, Complex.star_def, Complex.mul_conj, Complex.normSq_inv, ← Complex.ofReal_mul]
  congr 1
  have hp := Complex.normSq_pos.mpr hz
  field_simp [hp.ne']
  ring

private lemma frameFactor_metric (b c : Fin 2) (z : ℂ) (h : b ≠ c → z ≠ 0) :
    star (frameFactor b c z) * q (if b = c then z else z⁻¹) * frameFactor b c z = q z := by
  by_cases he : b = c
  · simp [frameFactor, he]
  · simpa [frameFactor, he] using q_inv z (h he)

private lemma frameValue_metric (i j : Fin 4) (p : Surface)
    (hi : p ∈ (chart i).source) (hj : p ∈ (chart j).source) :
    star (frameValue i j (chart i p)) * metricValue (chart j p) * frameValue i j (chart i p) =
      metricValue (chart i p) := by
  have h := chart_at_point i j p hi hj
  rw [h.2]
  unfold frameValue metricValue
  rw [star_mul']
  calc
    _ = (star (frameFactor (bits i 0) (bits j 0) (chart i p 0)) *
          q (transition i j (chart i p) 0) * frameFactor (bits i 0) (bits j 0) (chart i p 0)) *
        (star (frameFactor (bits i 1) (bits j 1) (chart i p 1)) *
          q (transition i j (chart i p) 1) * frameFactor (bits i 1) (bits j 1) (chart i p 1)) := by ring
    _ = _ := congrArg₂ (· * ·) (frameFactor_metric _ _ _ (h.1 0)) (frameFactor_metric _ _ _ (h.1 1))

private lemma metric_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) metric := by
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) q := by
    exact contDiff_const.add (contDiff_id.mul Complex.conjCLE.contDiff)
  change ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ((scalarCLM ℝ) ∘ metricValue)
  exact (scalarCLM ℝ).contDiff.comp
    ((hq.comp (coordCLM 0).contDiff).mul (hq.comp (coordCLM 1).contDiff))

private lemma metric_positive (z : Coord) : (metric z).PosDef := by
  have hm : metric z = Matrix.diagonal (fun _ => metricValue z) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    simp [metric, scalarMatrix, hij]
  rw [hm]
  apply Matrix.PosDef.diagonal
  intro i
  have hq (w : ℂ) : 0 < q w := by
    rw [q_real]
    exact_mod_cast (show 0 < 1 + Complex.normSq w by linarith [Complex.normSq_nonneg w])
  exact mul_pos (hq _) (hq _)

private def lineBundle : HermitianBundle atlas.{u} 1 4 where
  cover := boundedCover
  changeFrame i j z := scalarMatrix (frameValue i j z)
  holomorphic i j := ((scalarCLM ℂ).differentiable.comp (frameValue_diff i j)).differentiableOn
  identity i p _ := by
    ext a b
    have hab : a = b := Subsingleton.elim _ _
    simp [frameValue, frameFactor, scalarMatrix, Matrix.one_apply, hab]
  cocycle i j l p hi hj _ := by
    change scalarMatrix (frameValue j l (chart j p)) * scalarMatrix (frameValue i j (chart i p)) =
      scalarMatrix (frameValue i l (chart i p))
    rw [scalar_mul, frameValue_cocycle i j l p hi.1 hj.1]
  metric _ := metric
  smooth _ := metric_smooth.contDiffOn
  positive _ z _ := metric_positive z
  compatible i j p hi hj := by
    change scalarMatrix (metricValue (chart i p)) =
      (scalarMatrix (frameValue i j (chart i p))).conjTranspose *
        scalarMatrix (metricValue (chart j p)) * scalarMatrix (frameValue i j (chart i p))
    change scalarMatrix (metricValue (chart i p)) =
      scalarMatrix (star (frameValue i j (chart i p))) *
        scalarMatrix (metricValue (chart j p)) * scalarMatrix (frameValue i j (chart i p))
    rw [scalar_mul, scalar_mul, frameValue_metric i j p hi.1 hj.1]

private def pairSign (s t : Fin 4) (a : Fin 2) : ℤ :=
  if s = firstOfPair a ∧ t = secondOfPair a then 1
  else if t = firstOfPair a ∧ s = secondOfPair a then -1 else 0

private lemma basis_pair (s t : Fin 4) (a : Fin 2) :
    star (realCoordinateVector s a) * realCoordinateVector t a -
      star (realCoordinateVector t a) * realCoordinateVector s a =
      (2 : ℂ) * Complex.I * (pairSign s t a : ℂ) := by
  fin_cases s <;> fin_cases t <;> fin_cases a <;>
    apply Complex.ext <;>
    norm_num [realCoordinateVector, complexOfRealCoordinates, Pi.single_apply, firstOfPair,
      secondOfPair, pairSign, Fin.ext_iff, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]

private def basisCoeff (z : Coord) (s t : Fin 4) : ℝ :=
  (pairSign s t 0 : ℝ) * weight (z 0) + (pairSign s t 1 : ℝ) * weight (z 1)

private lemma curvature_basis (z : Coord) (s t : Fin 4) :
    chernCurvature metric z (realCoordinateVector s) (realCoordinateVector t) =
      scalarMatrix ((↑(2 * basisCoeff z s t) : ℂ) * Complex.I) := by
  rw [curvature_formula]
  congr 1
  simp only [Fin.sum_univ_two, basis_pair, q_real, basisCoeff, weight, div_eq_mul_inv]
  push_cast
  ring

private def permWeight (σ : Equiv.Perm (Fin 4)) (a b : Fin 2) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * pairSign (σ 0) (σ 1) a * pairSign (σ 2) (σ 3) b

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private lemma permWeight_sum (a b : Fin 2) :
    ∑ σ : Equiv.Perm (Fin 4), permWeight σ a b = if a = b then 0 else 4 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma trace_curvature (z : Coord) (s t u v : Fin 4) :
    (Matrix.trace (chernCurvature metric z (realCoordinateVector s) (realCoordinateVector t) *
        chernCurvature metric z (realCoordinateVector u) (realCoordinateVector v))).re =
      -4 * basisCoeff z s t * basisCoeff z u v := by
  rw [curvature_basis, curvature_basis, scalar_mul]
  simp [Matrix.trace, scalarMatrix, Complex.mul_re, Complex.mul_im]
  ring

private lemma wedge_formula (K : RealTwoForm 2) (z : Coord) :
    traceWedgeCoefficient (le_refl 2) K (chernCurvature metric z) =
      -8 * weight (z 0) * weight (z 1) := by
  have hsmall (a : Fin 2) : ¬ 2 ≤ a.val := by omega
  simp only [traceWedgeCoefficient, hsmall, if_false, Finset.prod_const_one, mul_one]
  have h (σ : Equiv.Perm (Fin 4)) :
      (Equiv.Perm.sign σ : ℤ) *
          (Matrix.trace (chernCurvature metric z (realCoordinateVector (σ 0)) (realCoordinateVector (σ 1)) *
            chernCurvature metric z (realCoordinateVector (σ 2)) (realCoordinateVector (σ 3)))).re =
        -4 * ((permWeight σ 0 0 : ℝ) * (weight (z 0) * weight (z 0)) +
          (permWeight σ 0 1 : ℝ) * (weight (z 0) * weight (z 1)) +
          (permWeight σ 1 0 : ℝ) * (weight (z 1) * weight (z 0)) +
          (permWeight σ 1 1 : ℝ) * (weight (z 1) * weight (z 1))) := by
    rw [trace_curvature]
    simp only [permWeight, basisCoeff, Int.cast_mul]
    ring
  change (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    (Matrix.trace (chernCurvature metric z (realCoordinateVector (σ 0)) (realCoordinateVector (σ 1)) *
      chernCurvature metric z (realCoordinateVector (σ 2)) (realCoordinateVector (σ 3)))).re) /
    2 ^ 2 = _
  simp only [h]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, permWeight_sum]
  norm_num
  ring

private def piece (i : Fin 4) : Set (Fin 4 → ℝ) :=
  (@complexOfRealCoordinates 2) ⁻¹'
    ((chart.{u} i).target ∩ (chart.{u} i).symm ⁻¹'
      {p | p ∈ boundedCover.{u}.opens i ∧ ∀ j < i, p ∉ boundedCover.{u}.opens j})

private lemma piece_zero :
    piece.{u} 0 = (@complexOfRealCoordinates 2) ⁻¹' Metric.ball (0 : Coord) 2 := by
  ext x
  let z := @complexOfRealCoordinates 2 x
  have hz : z ∈ (chart.{u} 0).target := by simp [chart_target]
  have hs := (chart.{u} 0).map_target hz
  have hr := (chart.{u} 0).right_inv hz
  change (z ∈ (chart.{u} 0).target ∧
    ((chart.{u} 0).symm z ∈ (chart.{u} 0).source ∧
      chart.{u} 0 ((chart.{u} 0).symm z) ∈ Metric.ball 0 2) ∧
      (∀ j < (0 : Fin 4), (chart.{u} 0).symm z ∉ boundedCover.{u}.opens j)) ↔
      z ∈ Metric.ball 0 2
  simp [hz, hs, hr]

private lemma continuous_realCoordinates : Continuous (@complexOfRealCoordinates 2) := by
  apply continuous_pi
  intro a
  change Continuous (fun x : Fin 4 → ℝ =>
    Complex.equivRealProdCLM.symm (x (firstOfPair a), x (secondOfPair a)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply _).prodMk (continuous_apply _))

private lemma piece_zero_bounded :
    piece.{u} 0 ⊆ Metric.closedBall (0 : Fin 4 → ℝ) 2 := by
  rw [piece_zero]
  intro x hx
  have hx' : ‖@complexOfRealCoordinates 2 x‖ < 2 := by
    simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hx
  have hb := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)).1 hx'
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro t
  fin_cases t
  · exact (Complex.abs_re_le_norm (@complexOfRealCoordinates 2 x 0)).trans (hb 0).le
  · exact (Complex.abs_im_le_norm (@complexOfRealCoordinates 2 x 0)).trans (hb 0).le
  · exact (Complex.abs_re_le_norm (@complexOfRealCoordinates 2 x 1)).trans (hb 1).le
  · exact (Complex.abs_im_le_norm (@complexOfRealCoordinates 2 x 1)).trans (hb 1).le

private def density (x : Fin 4 → ℝ) : ℝ :=
  8 * weight (@complexOfRealCoordinates 2 x 0) * weight (@complexOfRealCoordinates 2 x 1)

private lemma density_pos (x : Fin 4 → ℝ) : 0 < density x :=
  mul_pos (mul_pos (by norm_num) (weight_pos _)) (weight_pos _)

private lemma first_piece_pos : 0 < ∫ x in piece.{u} 0, density x := by
  have hc : Continuous density :=
    (continuous_const.mul (weight_smooth.continuous.comp
      ((continuous_apply 0).comp continuous_realCoordinates))).mul
        (weight_smooth.continuous.comp ((continuous_apply 1).comp continuous_realCoordinates))
  have hi : IntegrableOn density (piece.{u} 0) volume :=
    (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)).mono_set
      piece_zero_bounded
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (density_pos x).le) hi).2 ?_
  have hs : Function.support density = univ :=
    Set.eq_univ_of_forall fun x => (density_pos x).ne'
  rw [hs, univ_inter, piece_zero]
  apply (Metric.isOpen_ball.preimage continuous_realCoordinates).measure_pos (μ := volume)
  refine ⟨0, ?_⟩
  have hzero : @complexOfRealCoordinates 2 (0 : Fin 4 → ℝ) = (0 : Coord) := by
    funext a
    exact Complex.ext rfl rfl
  simp [hzero]

private lemma line_integral_negative :
    curvatureIntegral (le_refl 2) kahler.{u} lineBundle.{u} < 0 := by
  change (∑ i : Fin 4, ∫ x in piece.{u} i,
    traceWedgeCoefficient (le_refl 2) (localForm (@complexOfRealCoordinates 2 x))
      (chernCurvature metric (@complexOfRealCoordinates 2 x))) < 0
  simp only [wedge_formula]
  have he : ∀ x : Fin 4 → ℝ, -8 * weight (@complexOfRealCoordinates 2 x 0) *
      weight (@complexOfRealCoordinates 2 x 1) = -density x := by
    intro x
    simp [density, neg_mul]
  simp only [he]
  calc
    _ < ∑ _i : Fin 4, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact integral_nonpos fun x => neg_nonpos.mpr (density_pos x).le
      · refine ⟨0, Finset.mem_univ _, ?_⟩
        rw [integral_neg]
        exact neg_lt_zero.mpr first_piece_pos.{u}
    _ = 0 := Finset.sum_const_zero

end

end OMA.Mo412100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412100.main) := by
  intro h
  obtain ⟨s, hs⟩ := h 2 (le_refl 2) OMA.Mo412100.Surface 4 OMA.Mo412100.atlas OMA.Mo412100.kahler
  have hzero := hs 0 4 (OMA.Mo412100.zeroBundle OMA.Mo412100.atlas)
  rw [OMA.Mo412100.zero_integral, sign_zero] at hzero
  have hline := hs 1 4 OMA.Mo412100.lineBundle
  rw [← hzero, sign_eq_zero_iff] at hline
  exact (ne_of_lt OMA.Mo412100.line_integral_negative) hline
