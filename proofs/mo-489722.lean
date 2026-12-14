import OMAStatements.S_mo_489722

/- The crux is that for every smooth map F : ℝ⁴ → ℝ⁴, if
   ∑ i, F(x)ᵢ² = 1 for every x ∈ ℝ⁴, and for every x in the frontier
   of [-1,1]⁴ there is a neighborhood N of x such that for every y ∈ N
   we have F(y) = (√(∑ i, yᵢ²))⁻¹ • y, then False. -/

open Set Filter MeasureTheory OMA.S_mo_489722 Metric Matrix Complex
open scoped ContDiff Topology Manifold Matrix.Norms.Operator
noncomputable section

namespace GaugeCounterexample

abbrev R4 := Fin 4 → ℝ
abbrev e (i : Fin 4) : R4 := Pi.single i 1

def sq (x : R4) : ℝ := ∑ i, (x i)^2
def scale (x : R4) : ℝ := (Real.sqrt (sq x))⁻¹
def radial (x : R4) : R4 := scale x • x

private theorem sq_pos {x : R4} (hx : x ≠ 0) : 0 < sq x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun i ↦ (x i)^2) (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))

private theorem contDiff_sq : ContDiff ℝ ∞ sq := by
  unfold sq
  fun_prop

private theorem contDiffAt_scale {x : R4} (hx : x ≠ 0) : ContDiffAt ℝ ∞ scale x := by
  have hs : 0 < sq x := sq_pos hx
  exact (contDiff_sq.contDiffAt.sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne'

private def vol : R4 [⋀^Fin 4]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun x : Fin 4 → R4 ↦ (Matrix.of x).det)
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop

private theorem e_eq_one : Matrix.of e = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  change (Pi.single i (1 : ℝ) : R4) j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.one_apply_ne h, Pi.single_eq_of_ne (Ne.symm h)]

private theorem vol_insert (x : R4) (i : Fin 4) :
    vol (i.insertNth x (i.removeNth e)) = x i := by
  rw [Fin.insertNth_removeNth]
  change Matrix.det (Matrix.updateRow (Matrix.of e) i x) = x i
  rw [e_eq_one]
  have h : ∀ j : Fin 4, x j = ∑ k : Fin 4, x k • (1 : Matrix (Fin 4) (Fin 4) ℝ) k j := by
    intro j
    simp [Matrix.one_apply, Finset.sum_ite_eq', eq_comm]
  have h' : x = ∑ k : Fin 4, x k • (1 : Matrix (Fin 4) (Fin 4) ℝ) k := by
    ext j
    simpa using h j
  conv_lhs => rw [h']
  simpa only [Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix (Fin 4) (Fin 4) ℝ) i x

private def omega (F : R4 → R4) (x : R4) : R4 [⋀^Fin 3]→L[ℝ] ℝ :=
  (vol.curryLeft (F x)).compContinuousLinearMap (fderiv ℝ F x)

private def flux (F : R4 → R4) (i : Fin 4) (x : R4) : ℝ :=
  (-1 : ℤ)^i.val • omega F x (i.removeNth e)

private theorem flux_smooth (F : R4 → R4) (hf : ContDiff ℝ ∞ F) (i : Fin 4) :
    ContDiff ℝ ∞ (flux F i) := by
  unfold flux omega
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  have htuple : ContDiff ℝ ∞
      (fun x ↦ Matrix.vecCons (F x) (fderiv ℝ F x ∘ i.removeNth e)) := by
    apply contDiff_pi'
    intro j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simpa using hf
    · simp only [Matrix.cons_val_succ, Function.comp_apply]
      fun_prop
  have hv : ContDiff ℝ ∞
      (fun x ↦ vol (Matrix.vecCons (F x) (fderiv ℝ F x ∘ i.removeNth e))) :=
    vol.toContinuousMultilinearMap.contDiff.comp htuple
  simpa only [Int.cast_smul_eq_zsmul ℝ] using
    hv.const_smul (((-1 : ℤ)^i.val : ℤ) : ℝ)

private theorem extDeriv_omega_zero (F : R4 → R4) (hf : ContDiff ℝ ∞ F)
    (hSphere : ∀ x, sq (F x) = 1) (x : R4) : extDeriv (omega F) x e = 0 := by
  have hF := (hf.differentiable (by simp) x).hasFDerivAt
  let L : R4 →L[ℝ] ℝ := fderiv ℝ sq (F x)
  have hL : HasFDerivAt sq L (F x) :=
    (contDiff_sq.differentiable (by simp) _).hasFDerivAt
  have hcomp : L.comp (fderiv ℝ F x) = 0 := by
    have h := (hL.comp x hF).fderiv
    rw [show sq ∘ F = fun _ ↦ 1 from funext hSphere] at h
    simpa using h.symm
  have hL_ne : L ≠ 0 := by
    have hline : HasFDerivAt (fun t : ℝ ↦ t • F x)
        (ContinuousLinearMap.toSpanSingleton ℝ (F x)) 1 :=
      (ContinuousLinearMap.toSpanSingleton ℝ (F x)).hasFDerivAt
    have hLt : HasFDerivAt sq L ((fun t : ℝ ↦ t • F x) 1) := by simpa using hL
    have hh := (hLt.comp (1 : ℝ) hline).fderiv
    rw [show sq ∘ (fun t : ℝ ↦ t • F x) = fun t ↦ t^2 from by
      ext t
      simp only [Function.comp_apply, sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change t^2 * sq (F x) = t^2
      rw [hSphere, mul_one]] at hh
    have h2 : HasDerivAt (fun t : ℝ ↦ t^2) 2 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ))
    rw [h2.hasFDerivAt.fderiv] at hh
    intro hz
    have H := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) hh
    norm_num [hz] at H
  have hns : ¬ Function.Surjective (fderiv ℝ F x) := by
    intro hsurj
    apply hL_ne
    ext z
    obtain ⟨w, rfl⟩ := hsurj z
    exact congrArg (fun f : R4 →L[ℝ] ℝ ↦ f w) hcomp
  have hni : ¬ Function.Injective (fderiv ℝ F x) := by
    intro hi
    exact hns ((LinearMap.injective_iff_surjective (f := (fderiv ℝ F x).toLinearMap)).mp hi)
  have hd : ¬ LinearIndependent ℝ (fderiv ℝ F x ∘ e) := by
    intro hlin
    apply hni
    intro a b hab
    apply sub_eq_zero.mp
    apply (Pi.basisFun ℝ (Fin 4)).equivFun.injective
    change a - b = 0
    have hlin' := (Fintype.linearIndependent_iff.mp hlin) (a - b)
    have hsum : ∑ i : Fin 4, (a - b) i • e i = a - b := by
      ext j
      simp [Pi.single_apply, Finset.sum_ite_eq', eq_comm]
    have hs' : ∑ i : Fin 4, (a - b) i • (fderiv ℝ F x ∘ e) i = 0 := by
      calc
        _ = fderiv ℝ F x (∑ i : Fin 4, (a - b) i • e i) := by simp
        _ = 0 := by rw [hsum, map_sub, hab, sub_self]
    exact funext fun i ↦ hlin' hs' i
  unfold omega
  rw [extDeriv_pullback vol.curryLeft.differentiable.differentiableAt hf.contDiffAt (by simpa using (ENat.LEInfty.out (m := 2)))]
  exact (extDeriv vol.curryLeft (F x)).toAlternatingMap.map_linearDependent _ hd

set_option maxHeartbeats 800000 in
private theorem flux_radial_eq (x : R4) (hx : x ≠ 0) (i : Fin 4) :
    flux radial i x = scale x ^ 4 * x i := by
  have hs := (contDiffAt_scale hx).differentiableAt (by simp)
  let L := fderiv ℝ scale x
  have hrad : fderiv ℝ radial x =
      scale x • ContinuousLinearMap.id ℝ R4 + L.smulRight x :=
    (hs.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  rw [flux, omega, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, hrad]
  rw [← vol.map_insertNth i (radial x)
    ((scale x • ContinuousLinearMap.id ℝ R4 + L.smulRight x) ∘ i.removeNth e)]
  let B : Matrix (Fin 4) (Fin 4) ℝ := i.insertNth (scale x • x)
    (fun j ↦ scale x • e (i.succAbove j))
  let A : Matrix (Fin 4) (Fin 4) ℝ := i.insertNth (scale x • x)
    ((scale x • ContinuousLinearMap.id ℝ R4 + L.smulRight x) ∘ i.removeNth e)
  let c : Fin 4 → ℝ := i.insertNth 0 (fun j ↦ L (e (i.succAbove j)) / scale x)
  change A.det = _
  have hscale : scale x ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (sq_pos hx)).ne'
  have hAB : A.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c i (by simp [c])
    intro k l
    rcases eq_or_ne k i with rfl | hk
    · simp [A, B, c]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [A, B, c, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
        Function.comp_apply, Fin.removeNth, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
  rw [hAB]
  have hB : B = scale x • Matrix.of (i.insertNth x (i.removeNth e)) := by
    ext k l
    rcases eq_or_ne k i with rfl | hk
    · simp [B]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [B, Fin.removeNth]
  rw [hB, Matrix.det_smul]
  change scale x ^ Fintype.card (Fin 4) * vol (i.insertNth x (i.removeNth e)) = _
  rw [Fintype.card_fin, vol_insert]

private def Q : Set R4 := Icc (-1) 1

private theorem omega_diff (F : R4 → R4) (hf : ContDiff ℝ ∞ F) (x : R4) :
    DifferentiableAt ℝ (omega F) x := by
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  have hv : DifferentiableAt ℝ (fun y ↦ vol.curryLeft (F y)) x :=
    vol.curryLeft.differentiableAt.comp x (hf.differentiable (by simp) x)
  exact hv.continuousAlternatingMapCompContinuousLinearMap (hF'.differentiable (by simp) x)

private theorem face_mem_frontier (i : Fin 4) {y : Fin 3 → ℝ}
    (hy : y ∈ Icc (-1) 1) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    i.insertNth s y ∈ frontier Q := by
  have hq : Q = Set.pi univ fun _ ↦ Icc (-1 : ℝ) 1 := by
    ext x
    simp [Q, Set.mem_pi, Set.mem_Icc, Pi.le_def, forall_and]
  rw [frontier, (show IsClosed Q from isClosed_Icc).closure_eq, Set.mem_sdiff, hq,
    interior_pi_set Set.finite_univ]
  simp only [interior_Icc, Set.mem_pi, Set.mem_univ, true_implies]
  have hsi : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsi' : s ∉ Ioo (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  constructor
  · have h : i.insertNth s y ∈ Icc (-1 : R4) 1 :=
      Fin.insertNth_mem_Icc.mpr ⟨hsi, hy⟩
    simpa only [Set.mem_pi, Set.mem_univ, true_implies] using hq.subset (show i.insertNth s y ∈ Q from h)
  · intro hh
    apply hsi'
    simpa using hh i

private theorem no_radial_fill (F : R4 → R4) (hf : ContDiff ℝ ∞ F)
    (hSphere : ∀ x, sq (F x) = 1)
    (hBoundary : ∀ x ∈ frontier Q, F =ᶠ[𝓝 x] radial) : False := by
  have hdiv (x : R4) : ∑ i : Fin 4, fderiv ℝ (flux F i) x (e i) = 0 := by
    have h := extDeriv_apply (omega_diff F hf x) e
    rw [extDeriv_omega_zero F hf hSphere] at h
    calc
      _ = ∑ i : Fin 4, (-1 : ℤ)^i.val • fderiv ℝ
          (fun y ↦ omega F y (i.removeNth e)) x (e i) := by
        apply Finset.sum_congr rfl
        intro i _
        have heq : flux F i = (((-1 : ℤ)^i.val : ℤ) : ℝ) •
            (fun y ↦ omega F y (i.removeNth e)) := by
          ext y
          exact (Int.cast_smul_eq_zsmul ℝ _ _).symm
        rw [heq, fderiv_const_smul_field]
        exact Int.cast_smul_eq_zsmul ℝ _ _
      _ = 0 := h.symm
  have H := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (E := ℝ) (-1 : R4) 1 (by intro i; norm_num)
    (flux F) (fun i x ↦ fderiv ℝ (flux F i) x) ∅ Set.countable_empty
    (fun i ↦ (flux_smooth F hf i).continuous.continuousOn)
    (fun x _ i ↦ ((flux_smooth F hf i).differentiable (by simp) x).hasFDerivAt)
    (by simp only [hdiv]; exact integrableOn_zero)
  simp only [hdiv, integral_zero] at H
  have hb (i : Fin 4) (y : Fin 3 → ℝ) (hy : y ∈ Icc (-1) 1)
      (s : ℝ) (hs : s = -1 ∨ s = 1) :
      flux F i (i.insertNth s y) = scale (i.insertNth s y)^4 * s := by
    have he := hBoundary _ (face_mem_frontier i hy s hs)
    have hn : (i.insertNth s y : R4) ≠ 0 := by
      intro hz
      have hh := congrFun hz i
      rcases hs with rfl | rfl <;> norm_num at hh
    simpa [flux, omega, he.eq_of_nhds, he.fderiv_eq] using
      flux_radial_eq (i.insertNth s y) hn i
  let face : Set (Fin 3 → ℝ) := Icc (-1) 1
  have hsign (i : Fin 4) (y : Fin 3 → ℝ) (hy : y ∈ face) :
      0 < flux F i (i.insertNth 1 y) - flux F i (i.insertNth (-1) y) := by
    rw [hb i y hy 1 (Or.inr rfl), hb i y hy (-1) (Or.inl rfl)]
    have hp (s : ℝ) (hs : s ≠ 0) : 0 < scale (i.insertNth s y) := by
      apply inv_pos.mpr
      apply Real.sqrt_pos.mpr
      apply sq_pos
      intro hz
      apply hs
      simpa using congrFun hz i
    have h1 := pow_pos (hp 1 one_ne_zero) 4
    have h2 := pow_pos (hp (-1) (by norm_num)) 4
    linarith
  have hflux (i : Fin 4) : 0 <
      (∫ x in face, flux F i (i.insertNth 1 x)) -
      (∫ x in face, flux F i (i.insertNth (-1) x)) := by
    have hi (s : ℝ) : IntegrableOn (fun x ↦ flux F i (i.insertNth s x)) face := by
      exact ((flux_smooth F hf i).continuous.comp
        (show Continuous (fun x : Fin 3 → ℝ ↦ i.insertNth s x) by fun_prop)).continuousOn.integrableOn_compact
          isCompact_Icc
    rw [← integral_sub (hi 1) (hi (-1))]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ (hsign i x hx).le)
      ((hi 1).sub (hi (-1)))]
    have hset : Function.support
        (fun x ↦ flux F i (i.insertNth 1 x) - flux F i (i.insertNth (-1) x)) ∩ face = face :=
      Set.inter_eq_right.mpr fun x hx ↦ (hsign i x hx).ne'
    rw [hset, show face = Icc (-1) 1 from rfl, Real.volume_Icc_pi]
    norm_num
  have H' : (0 : ℝ) = ∑ i : Fin 4,
      ((∫ x in face, flux F i (i.insertNth 1 x)) -
      (∫ x in face, flux F i (i.insertNth (-1) x))) := H
  have hpos := Finset.sum_pos (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦ hflux i)
    Finset.univ_nonempty
  linarith


universe u
section

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]

private instance liftCharted : ChartedSpace H (ULift.{u} X) where
  atlas := (fun c : OpenPartialHomeomorph X H ↦
    (Homeomorph.ulift : ULift.{u} X ≃ₜ X).toOpenPartialHomeomorph.trans c) '' atlas H X
  chartAt p := (Homeomorph.ulift : ULift.{u} X ≃ₜ X).toOpenPartialHomeomorph.trans (chartAt H p.down)
  mem_chart_source p := ⟨mem_univ _, mem_chart_source H p.down⟩
  chart_mem_atlas p := ⟨chartAt H p.down, chart_mem_atlas H p.down, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (I : ModelWithCorners ℝ E H)

private instance liftManifold [IsManifold I ∞ X] : IsManifold I ∞ (ULift.{u} X) :=
  isManifold_of_contDiffOn I ∞ _ (by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    have hh := (contDiffGroupoid ∞ I).compatible hc hd
    have hh' : ContDiffOn ℝ ∞ (I ∘ c.symm ≫ₕ d ∘ I.symm)
        (I.symm ⁻¹' (c.symm ≫ₕ d).source ∩ range I) := hh.1
    apply hh'.mono
    intro x hx
    refine ⟨?_, hx.2⟩
    exact ⟨hx.1.1.1, hx.1.2.2⟩)

private theorem up_smooth : ContMDiff I I ∞ (ULift.up : X → ULift.{u} X) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(Homeomorph.ulift.symm : X ≃ₜ ULift.{u} X).continuous.continuousAt, ?_⟩
  exact (contMDiffAt_iff.mp ((contMDiff_id : ContMDiff I I ∞ (id : X → X)) x)).2

private theorem down_smooth : ContMDiff I I ∞ (ULift.down : ULift.{u} X → X) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(Homeomorph.ulift : ULift.{u} X ≃ₜ X).continuous.continuousAt, ?_⟩
  exact (contMDiffAt_iff.mp ((contMDiff_id : ContMDiff I I ∞ (id : X → X)) x.down)).2


end
abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev Sphere4 := Metric.sphere (0 : E5) 1
abbrev S4 := ULift.{u} Sphere4

local instance : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩


private theorem sq_nonneg' (x : R4) : 0 ≤ sq x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

private theorem sq_smul (a : ℝ) (x : R4) : sq (a • x) = a^2 * sq x := by
  simp [sq, Pi.smul_apply, mul_pow, ← Finset.mul_sum]


private theorem cube_eq_ball : Q = closedBall (0 : R4) 1 := by
  ext x
  simp only [Q, Set.mem_Icc, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le, Pi.le_def, Pi.neg_apply, Pi.one_apply, forall_and]

private theorem frontier_connect : IsConnected (frontier Q) := by
  rw [cube_eq_ball, frontier_closedBall _ one_ne_zero]
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  norm_num

private def unproject (x : R4) : E5 :=
  WithLp.toLp 2 ((Fin.last 4).insertNth (α := fun _ ↦ ℝ) ((sq x - 1) / (1 + sq x))
    (fun i ↦ 2 * x i / (1 + sq x)))

private theorem unproject_smooth : ContDiff ℝ ∞ unproject := by
  apply contDiff_piLp'
  intro i
  have hden (x : R4) : 1 + sq x ≠ 0 := by linarith [sq_nonneg' x]
  rcases eq_or_ne i (Fin.last 4) with rfl | hi
  · simp [unproject]
    exact (contDiff_sq.sub contDiff_const).div (contDiff_const.add contDiff_sq) hden
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [unproject]
    exact (contDiff_const.mul (ContinuousLinearMap.proj j : R4 →L[ℝ] ℝ).contDiff).div
      (contDiff_const.add contDiff_sq) hden

private theorem unproject_mem (x : R4) : unproject x ∈ Metric.sphere (0 : E5) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hden : 1 + sq x ≠ 0 := by linarith [sq_nonneg' x]
  have h : ‖unproject x‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ i : Fin 5, ‖((Fin.last 4).insertNth (α := fun _ ↦ ℝ) ((sq x - 1) / (1 + sq x))
      (fun j : Fin 4 ↦ 2 * x j / (1 + sq x))) i‖ ^ 2 = 1
    rw [Fin.sum_univ_succAbove _ (Fin.last 4)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.norm_eq_abs,
      sq_abs, div_pow, mul_pow, ← Finset.mul_sum, ← Finset.sum_div]
    change (sq x - 1)^2 / (1 + sq x)^2 + (2 : ℝ)^2 * sq x / (1 + sq x)^2 = 1
    field_simp
    ring
  nlinarith [norm_nonneg (unproject x)]

private def liftSphere (x : R4) : S4 := ⟨⟨unproject x, unproject_mem x⟩⟩

private theorem lift_smooth : ContMDiff 𝓘(ℝ, R4) (BaseModel 4) ∞ liftSphere :=
  (up_smooth (BaseModel 4)).comp (unproject_smooth.contMDiff.codRestrict_sphere unproject_mem)

private def project (p : S4) : R4 := fun i ↦ p.down.val i.castSucc

private theorem project_smooth : ContMDiff (BaseModel 4) 𝓘(ℝ, R4) ∞ project := by
  have h : ContDiff ℝ ∞ (fun p : E5 ↦ (fun i : Fin 4 ↦ p i.castSucc) : E5 → R4) := by
    apply contDiff_pi'
    intro i
    exact (ContinuousLinearMap.proj i.castSucc : (Fin 5 → ℝ) →L[ℝ] ℝ).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).contDiff
  exact h.contMDiff.comp (contMDiff_coe_sphere.comp (down_smooth (BaseModel 4)))

private theorem project_lift (x : R4) :
    project (liftSphere x) = (2 / (1 + sq x)) • x := by
  ext i
  change ((Fin.last 4).insertNth (α := fun _ ↦ ℝ) ((sq x - 1) / (1 + sq x))
    (fun j : Fin 4 ↦ 2 * x j / (1 + sq x))) i.castSucc = (2 / (1 + sq x)) * x i
  rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
  ring

private theorem cube_boundary_sq {x : R4} (hx : x ∈ frontier Q) : 1 ≤ sq x ∧ sq x ≤ 4 := by
  rw [cube_eq_ball, frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
  have hb : ∀ i, |x i| ≤ 1 := fun i ↦ by simpa [hx, Real.norm_eq_abs] using norm_le_pi_norm x i
  have hmax : ∃ i, 1 ≤ |x i| := by
    by_contra! h
    have hn : ‖x‖ < 1 := (pi_norm_lt_iff (by norm_num)).2 fun i ↦ by simpa [Real.norm_eq_abs] using h i
    linarith
  rcases hmax with ⟨i, hi⟩
  constructor
  · have hi' : 1 ≤ (x i)^2 := by nlinarith [sq_abs (x i)]
    exact hi'.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
  · calc
      sq x ≤ ∑ _ : Fin 4, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [hb i, abs_nonneg (x i), sq_abs (x i)]
      _ = 4 := by norm_num

private def U : Set S4 := {p | 1 / 10 < sq (project p)}
private def D : Set S4 := liftSphere '' frontier Q

private theorem isOpen_U : IsOpen U :=
  isOpen_lt continuous_const (contDiff_sq.continuous.comp project_smooth.continuous)

private theorem D_compact : IsCompact D := by
  have hQ : IsClosed Q := isClosed_Icc
  have hsub : frontier Q ⊆ Q := frontier_subset_closure.trans hQ.closure_eq.subset
  exact (isCompact_Icc.of_isClosed_subset isClosed_frontier hsub).image lift_smooth.continuous

private theorem D_subset_U : D ⊆ U := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h₁, h₂⟩ := cube_boundary_sq hx
  change (1 : ℝ)/10 < sq (project (liftSphere x))
  rw [project_lift, sq_smul, div_pow, div_mul_eq_mul_div]
  have hp : 0 < (1 + sq x)^2 := by positivity
  apply (lt_div_iff₀ hp).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by linarith : 0 ≤ 1 + sq x)]


abbrev Mat := ComplexMatrix 2

def dot (x y : R4) : ℝ := ∑ i, x i * y i
def z0 (x : R4) : ℂ := ⟨x 0, x 1⟩
def z1 (x : R4) : ℂ := ⟨x 2, x 3⟩
def quat (x : R4) : Mat := !![z0 x, z1 x; -star (z1 x), star (z0 x)]

private theorem quat_add (x y : R4) : quat (x+y) = quat x + quat y := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [quat, z0, z1, Complex.ext_iff, add_comm]

private theorem quat_smul (a : ℝ) (x : R4) : quat (a • x) = a • quat x := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [quat, z0, z1, Complex.ext_iff]

private def quatL : R4 →ₗ[ℝ] Mat where
  toFun := quat
  map_add' := quat_add
  map_smul' := quat_smul

private def quatCLM : R4 →L[ℝ] Mat := quatL.toContinuousLinearMap

private def coeffL (i j : Fin 2) : Mat →ₗ[ℝ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coeff (i j : Fin 2) : Mat →L[ℝ] ℂ := (coeffL i j).toContinuousLinearMap

private def extract (A : Mat) : R4 := ![(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im]

private theorem extract_quat (x : R4) : extract (quat x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem extract_smooth : ContDiff ℝ ∞ extract := by
  apply contDiff_pi'
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (coeff 0 0).contDiff
  · exact Complex.imCLM.contDiff.comp (coeff 0 0).contDiff
  · exact Complex.reCLM.contDiff.comp (coeff 0 1).contDiff
  · exact Complex.imCLM.contDiff.comp (coeff 0 1).contDiff

private theorem sq_extract (g : SU 2) : sq (extract g.val) = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have h := congrArg (fun A : Mat ↦ (A 0 0).re) hu
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.mul_conj, Complex.normSq_apply, Matrix.one_apply] at h
  simp [sq, extract, Fin.sum_univ_succ]
  linarith

private theorem quat_det (x : R4) : (quat x).det = (sq x : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [quat, Complex.mul_conj, Complex.normSq_apply, sq, z0, z1,
    Complex.ext_iff, Fin.sum_univ_succ, pow_two]
  ring

private theorem quat_unit (x : R4) (hx : sq x = 1) : quat x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, by simp [quat_det, hx]⟩
  have h := hx
  simp [sq, Fin.sum_univ_succ, pow_two] at h
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      quat, Complex.mul_conj, Matrix.one_apply, Complex.normSq_apply, z0, z1, Complex.ext_iff, pow_two] <;>
    (first | trivial | linear_combination h | ring) <;> trivial

private theorem quat_product_trace (x y : R4) :
    Matrix.trace ((quat x)ᴴ * quat y) = (2 * dot x y : ℝ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    quat, dot, Fin.sum_univ_succ, z0, z1, Complex.ext_iff]
  constructor <;> ring

private theorem quat_product_symm (x y : R4) :
    (quat x)ᴴ * quat y + (quat y)ᴴ * quat x = ((2 * dot x y : ℝ) : ℂ) • (1 : Mat) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, quat,
      Matrix.one_apply, dot, Fin.sum_univ_succ, z0, z1, Complex.ext_iff] <;>
    constructor <;> ring

private theorem hasFDeriv_sq (x : R4) :
    HasFDerivAt sq (∑ i : Fin 4, (2 * x i) • (ContinuousLinearMap.proj i : R4 →L[ℝ] ℝ)) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  simpa using ((ContinuousLinearMap.proj i : R4 →L[ℝ] ℝ).hasFDerivAt.pow 2 :
    HasFDerivAt (fun z : R4 ↦ (z i)^2) _ x)

private def regularizer (t : ℝ) : ℝ :=
  t + Real.smoothTransition (1 - 20 * t)

private theorem regularizer_pos {t : ℝ} (ht : 0 ≤ t) : 0 < regularizer t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [regularizer, Real.smoothTransition.one]
  · exact add_pos_of_pos_of_nonneg ht (Real.smoothTransition.nonneg _)

private def q (p : S4) : R4 :=
  (Real.sqrt (regularizer (sq (project p))))⁻¹ • project p

private theorem q_smooth : ContMDiff (BaseModel 4) 𝓘(ℝ, R4) ∞ q := by
  intro p
  have hsq : ContMDiff (BaseModel 4) 𝓘(ℝ, ℝ) ∞ (sq ∘ project) :=
    contDiff_sq.contMDiff.comp project_smooth
  have hr : ContDiff ℝ ∞ regularizer := by
    unfold regularizer
    exact contDiff_id.add (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hp := regularizer_pos (sq_nonneg' (project p))
  have hf : ContDiffAt ℝ ∞ (fun t ↦ (Real.sqrt (regularizer t))⁻¹) (sq (project p)) :=
    (hr.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  exact (hf.contMDiffAt.comp p hsq.contMDiffAt).smul project_smooth.contMDiffAt

private theorem q_radial {p : S4} (hp : p ∈ closure U) : q p = radial (project p) := by
  have hclosed : IsClosed {p : S4 | 1 / 10 ≤ sq (project p)} :=
    isClosed_le continuous_const (contDiff_sq.continuous.comp project_smooth.continuous)
  have hsub : closure U ⊆ {p : S4 | 1 / 10 ≤ sq (project p)} :=
    closure_minimal (fun p hp ↦ show (1 : ℝ) / 10 ≤ sq (project p) from le_of_lt (show (1 : ℝ) / 10 < sq (project p) from hp)) hclosed
  have hh : (1 : ℝ) - 20 * sq (project p) ≤ 0 := by
    have hp' : (1 : ℝ) / 10 ≤ sq (project p) := hsub hp
    linarith
  simp [q, radial, scale, regularizer, Real.smoothTransition.zero_of_nonpos hh]

private theorem q_unit {p : S4} (hp : p ∈ closure U) : sq (q p) = 1 := by
  rw [q_radial hp]
  have hclosed : IsClosed {p : S4 | 1 / 10 ≤ sq (project p)} :=
    isClosed_le continuous_const (contDiff_sq.continuous.comp project_smooth.continuous)
  have hsub : closure U ⊆ {p : S4 | 1 / 10 ≤ sq (project p)} :=
    closure_minimal (fun p hp ↦ show (1 : ℝ) / 10 ≤ sq (project p) from le_of_lt (show (1 : ℝ) / 10 < sq (project p) from hp)) hclosed
  have hp' : (0 : ℝ) < sq (project p) := lt_of_lt_of_le (by norm_num) (hsub hp)
  unfold radial scale
  rw [sq_smul, inv_pow, Real.sq_sqrt hp'.le, inv_mul_cancel₀ hp'.ne']

universe v

private def bundle : PrincipalBundle.{_, v} 4 2 S4 where
  Index := PUnit.{v+1}
  patch _ := univ
  isOpen_patch _ := isOpen_univ
  covers _ := ⟨PUnit.unit, mem_univ _⟩
  transition _ _ _ := 1
  smooth_transition _ _ _ _ := contMDiffOn_const
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ _ _ := one_mul _

private def gaugeVal (p : S4) : SU 2 :=
  if h : sq (q p) = 1 then ⟨quat (q p), quat_unit _ h⟩ else 1

private theorem gaugeVal_eq {p : S4} (hp : p ∈ closure U) :
    (gaugeVal p).val = quat (q p) := by simp [gaugeVal, q_unit hp]

private def gauge : GaugeOn bundle (closure U) where
  value _ := gaugeVal
  smooth_value i row col := by
    refine ((coeff row col).contDiff.contMDiff.comp
      (quatCLM.contDiff.contMDiff.comp q_smooth)).contMDiffOn.congr ?_
    intro p hp
    exact congrArg (fun A : Mat ↦ A row col) (gaugeVal_eq hp.2)
  compatible i j _ _ _ _ := by simp [bundle]

private theorem pullback_one (p : S4) (B : Mat) (v : TangentSpace (BaseModel 4) p)
    (s : Set S4) : pullbackForm s (fun _ ↦ (1 : SU 2)) p B v = B := by
  simp [pullbackForm, mfderivWithin_const]
  rfl

private def connZero : Connection bundle where
  form _ _ := 0
  smooth_form _ _ _ := by simpa using (contMDiffOn_const (c := (0 : ℂ)))
  lie_algebra _ _ _ _ := by simp
  compatible _ _ p _ v := (pullback_one p 0 v _).symm

private def dq (p : S4) : TangentSpace (BaseModel 4) p →L[ℝ] R4 :=
  mfderiv (BaseModel 4) 𝓘(ℝ, R4) q p

private theorem dot_add (x y z : R4) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_smul (a : ℝ) (x y : R4) : dot x (a • y) = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def connectionLinear (x : R4) : R4 →ₗ[ℝ] Mat where
  toFun y := (quat x)ᴴ * quat y - (dot x y : ℂ) • (1 : Mat)
  map_add' y z := by simp [quat_add, dot_add, mul_add, add_smul]; abel
  map_smul' a y := by
    simp only [quat_smul, dot_smul, Complex.ofReal_mul, RingHom.id_apply, mul_smul_comm,
      smul_sub]
    congr 1
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul, mul_assoc]

private theorem connectionLinear_lie (x y : R4) :
    (connectionLinear x y)ᴴ = -(connectionLinear x y) ∧
      Matrix.trace (connectionLinear x y) = 0 := by
  change ((quat x)ᴴ * quat y - (dot x y : ℂ) • (1 : Mat))ᴴ =
      -((quat x)ᴴ * quat y - (dot x y : ℂ) • (1 : Mat)) ∧
      Matrix.trace ((quat x)ᴴ * quat y - (dot x y : ℂ) • (1 : Mat)) = 0
  constructor
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    have h := quat_product_symm x y
    push_cast at h
    rw [two_mul, add_smul] at h
    calc
      _ = ((quat x)ᴴ * quat y + (quat y)ᴴ * quat x) -
          (quat x)ᴴ * quat y - (dot x y : ℂ) • (1 : Mat) := by abel
      _ = _ := by rw [h]; abel
  · simp [Matrix.trace_sub, quat_product_trace, Matrix.trace_smul, Matrix.trace_one, two_mul] <;> ring

private theorem tangent_q_smooth :
    ContMDiff (BaseModel 4).tangent 𝓘(ℝ, R4) ∞
      (fun p : TangentBundle (BaseModel 4) S4 ↦ dq p.1 p.2) :=
  (contMDiff_snd_tangentBundle_modelSpace R4 𝓘(ℝ, R4)).comp
    (q_smooth.contMDiff_tangentMap (by simp))

private theorem connection_entry_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (fun v : R4 × R4 ↦ connectionLinear v.1 v.2 i j) := by
  change ContDiff ℝ ∞
    (fun v : R4 × R4 ↦ ((quat v.1)ᴴ * quat v.2 - (dot v.1 v.2 : ℂ) • (1 : Mat)) i j)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, dot]
  have hq' (i j : Fin 2) : ContDiff ℝ ∞ (fun v : R4 ↦ quat v i j) :=
    (coeff i j).contDiff.comp quatCLM.contDiff
  have ha (k : Fin 2) : ContDiff ℝ ∞ (fun v : R4 × R4 ↦ star (quat v.1 k i)) :=
    Complex.conjCLE.contDiff.comp ((hq' k i).comp contDiff_fst)
  have hprod : ContDiff ℝ ∞ (fun v : R4 × R4 ↦
      ∑ k : Fin 2, star (quat v.1 k i) * quat v.2 k j) :=
    ContDiff.sum fun k _ ↦ (ha k).mul ((hq' k j).comp contDiff_snd)
  have hdot : ContDiff ℝ ∞ (fun v : R4 × R4 ↦ ∑ k : Fin 4, v.1 k * v.2 k) := by
    apply ContDiff.sum
    intro k _
    exact ((ContinuousLinearMap.proj k : R4 →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul
      ((ContinuousLinearMap.proj k : R4 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact hprod.sub ((Complex.ofRealCLM.contDiff.comp hdot).mul contDiff_const)

private theorem tangent_proj_smooth :
    ContMDiff (BaseModel 4).tangent (BaseModel 4) ∞
      (fun p : TangentBundle (BaseModel 4) S4 ↦ p.1) :=
  Bundle.contMDiff_proj (TangentSpace (BaseModel 4) : S4 → Type)

private theorem tangent_coordinates_smooth :
    ContMDiff (BaseModel 4).tangent 𝓘(ℝ, R4 × R4) ∞
      (fun p : TangentBundle (BaseModel 4) S4 ↦ (q p.1, dq p.1 p.2)) :=
  (q_smooth.comp tangent_proj_smooth).prodMk_space tangent_q_smooth

set_option maxHeartbeats 3000000 in
private theorem conn_entry_smooth (i j : Fin 2) :
    ContMDiff (BaseModel 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle (BaseModel 4) S4 ↦ connectionLinear (q p.1) (dq p.1 p.2) i j) :=
  by
    have h : ContMDiff 𝓘(ℝ, R4 × R4) 𝓘(ℝ, ℂ) ∞
        (fun v : R4 × R4 ↦ connectionLinear v.1 v.2 i j) :=
      (connection_entry_contDiff i j).contMDiff
    change ContMDiff (BaseModel 4).tangent 𝓘(ℝ, ℂ) ∞
      ((fun v : R4 × R4 ↦ connectionLinear v.1 v.2 i j) ∘
        (fun p : TangentBundle (BaseModel 4) S4 ↦ (q p.1, dq p.1 p.2)))
    exact ContMDiff.comp
      (f := fun p : TangentBundle (BaseModel 4) S4 ↦ (q p.1, dq p.1 p.2))
      (g := fun v : R4 × R4 ↦ connectionLinear v.1 v.2 i j)
      h tangent_coordinates_smooth

private def connGauge : Connection bundle where
  form _ p := (connectionLinear (q p)).comp (dq p).toLinearMap
  smooth_form _ i j := (conn_entry_smooth i j).contMDiffOn
  lie_algebra _ p _ v := connectionLinear_lie (q p) (dq p v)
  compatible _ _ p _ v := (pullback_one p _ v _).symm
private theorem dot_dq_zero {p : S4} (hp : p ∈ U) (v : TangentSpace (BaseModel 4) p) :
    dot (q p) (dq p v) = 0 := by
  have hconst :
      mfderiv (BaseModel 4) 𝓘(ℝ, ℝ) (sq ∘ q) p =
        mfderiv (BaseModel 4) 𝓘(ℝ, ℝ) (fun _ : S4 ↦ (1 : ℝ)) p := by
    rw [← mfderivWithin_of_mem_nhds (isOpen_U.mem_nhds hp),
      ← mfderivWithin_of_mem_nhds (isOpen_U.mem_nhds hp)]
    exact mfderivWithin_congr_of_mem (fun y hy ↦ q_unit (subset_closure hy)) hp
  have hh := congrArg (fun L : TangentSpace (BaseModel 4) p →L[ℝ] ℝ ↦ L v) hconst
  have hc : mfderiv (BaseModel 4) 𝓘(ℝ, ℝ) (sq ∘ q) p v =
      mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) sq (q p) (dq p v) :=
    mfderiv_comp_apply p ((hasFDeriv_sq (q p)).differentiableAt.mdifferentiableAt)
      (q_smooth.mdifferentiableAt (by simp)) v
  have hh' : mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) sq (q p) (dq p v) =
      mfderiv (BaseModel 4) 𝓘(ℝ, ℝ) (fun _ : S4 ↦ (1 : ℝ)) p v := hc.symm.trans hh
  clear hh
  rw [mfderiv_eq_fderiv, (hasFDeriv_sq (q p)).fderiv] at hh'
  have hs : (∑ i : Fin 4, (2 * q p i) • (ContinuousLinearMap.proj i : R4 →L[ℝ] ℝ))
      (dq p v) = 0 := by
    have hz : (mfderiv (BaseModel 4) 𝓘(ℝ, ℝ) (fun _ : S4 ↦ (1 : ℝ)) p v : ℝ) = 0 := by
      simp [mfderiv_const]
    exact hh'.trans hz
  have hEval (a b : R4) : (∑ i : Fin 4, (2 * a i) •
      (ContinuousLinearMap.proj i : R4 →L[ℝ] ℝ)) b = 2 * dot a b := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dot, Finset.mul_sum, mul_assoc]
  have htwo := (hEval (q p) (dq p v)).symm.trans hs
  linarith

private theorem inv_val (g : SU 2) : (g⁻¹).val = g.valᴴ := rfl

private theorem gauge_conjugates :
    ConjugatesOn gauge U connZero connGauge := by
  refine ⟨subset_closure, ?_⟩
  intro i p hp v
  have hpU : p ∈ U := hp.2
  change pullbackForm (univ ∩ U) gaugeVal p 0 v = connectionLinear (q p) (dq p v)
  rw [univ_inter]
  have hm : Matrix.of (fun row col ↦
      mfderivWithin (BaseModel 4) 𝓘(ℝ, ℂ) (fun y ↦ (gaugeVal y).val row col)
        U p v) = quat (dq p v) := by
    ext row col
    change mfderivWithin (BaseModel 4) 𝓘(ℝ, ℂ) (fun y ↦ (gaugeVal y).val row col) U p v = _
    rw [mfderivWithin_congr_of_mem
      (f := fun y ↦ (coeff row col) (quatCLM (q y)))
      (fun y hy ↦ congrArg (fun A : Mat ↦ A row col) (gaugeVal_eq (subset_closure hy))) hpU]
    rw [mfderivWithin_of_mem_nhds (isOpen_U.mem_nhds hpU)]
    have hl : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, ℂ) ((coeff row col).comp quatCLM) (q p) :=
      ((coeff row col).comp quatCLM).differentiableAt.mdifferentiableAt
    change mfderiv (BaseModel 4) 𝓘(ℝ, ℂ) (((coeff row col).comp quatCLM) ∘ q) p v = _
    calc
      _ = mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℂ) ((coeff row col).comp quatCLM) (q p) (dq p v) :=
        mfderiv_comp_apply p hl (q_smooth.mdifferentiableAt (by simp)) v
      _ = _ := by rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
  simp [pullbackForm, hm, inv_val, gaugeVal_eq (subset_closure hpU), connectionLinear,
    dot_dq_zero hpU]
private def adjointL : Mat →ₗ[ℝ] Mat where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' a A := by simp

private def adjointCLM : Mat →L[ℝ] Mat := adjointL.toContinuousLinearMap

private theorem adjoint_smooth : ContDiff ℝ ∞ (fun A : Mat ↦ Aᴴ) :=
  adjointCLM.contDiff

private def singleL (i j : Fin 2) : ℂ →ₗ[ℝ] Mat where
  toFun z := Matrix.single i j z
  map_add' z w := by ext a b; by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [Matrix.single, ha, hb, Ne.symm, eq_comm]
  map_smul' r z := by ext a b; by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [Matrix.single, ha, hb, Ne.symm, eq_comm]

private theorem matrix_smooth {f : R4 → Mat}
    (h : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun x ↦ f x i j)) : ContDiff ℝ ∞ f := by
  have heq : f = fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (f x i j) := by
    funext x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.sum_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (singleL i j).toContinuousLinearMap.contDiff.comp (h i j)

private theorem su_conj_mul (g : SU 2) : g.valᴴ * g.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1

private theorem su_mul_conj (g : SU 2) : g.val * g.valᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1

private theorem matrix_ratio_const (V : Set R4) (hVo : IsOpen V) (hVc : IsPreconnected V)
    (G H : R4 → Mat) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hGu : ∀ x ∈ V, G x * (G x)ᴴ = 1 ∧ (G x)ᴴ * G x = 1)
    (hHu : ∀ x ∈ V, H x * (H x)ᴴ = 1)
    (hEq : ∀ x ∈ V, ∀ v, (G x)ᴴ * fderiv ℝ G x v = (H x)ᴴ * fderiv ℝ H x v) :
    ∃ C : Mat, ∀ x ∈ V, H x * (G x)ᴴ = C := by
  have hGd := hG.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hHd := hH.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  let Gstar (x : R4) := (G x)ᴴ
  have hGsd : Differentiable ℝ Gstar :=
    (adjoint_smooth.comp hG).differentiable (by simp)
  refine hVo.exists_is_const_of_fderiv_eq_zero hVc
    (hHd.mul hGsd).differentiableOn (f := fun x ↦ H x * Gstar x) ?_
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  have hu : (fun y ↦ Gstar y * G y) =ᶠ[𝓝 x] fun _ ↦ (1 : Mat) := by
    filter_upwards [hVo.mem_nhds hx] with y hy
    exact (hGu y hy).2
  have hu' := congrArg (fun L : R4 →L[ℝ] Mat ↦ L v) hu.fderiv_eq
  have hderiv : Gstar x * fderiv ℝ G x v + fderiv ℝ Gstar x v * G x = 0 := by
    have hformula : fderiv ℝ (fun y ↦ Gstar y * G y) x v =
        Gstar x * fderiv ℝ G x v + fderiv ℝ Gstar x v * G x :=
      congrArg (fun L : R4 →L[ℝ] Mat ↦ L v) (fderiv_fun_mul' (hGsd x) (hGd x))
    have hz : fderiv ℝ (fun _ : R4 ↦ (1 : Mat)) x = 0 := fderiv_const_apply _
    exact hformula.symm.trans (hu'.trans (congrArg (fun L : R4 →L[ℝ] Mat ↦ L v) hz))
  have hstar : fderiv ℝ Gstar x v =
      -((Gstar x * fderiv ℝ G x v) * Gstar x) := by
    have h := congrArg (fun A : Mat ↦ A * Gstar x) hderiv
    simp only [add_mul, mul_assoc, show G x * Gstar x = 1 from (hGu x hx).1,
      mul_one, zero_mul] at h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left (by simpa only [mul_assoc] using h)
  have hdiffH : fderiv ℝ H x v = H x * (Gstar x * fderiv ℝ G x v) := by
    rw [hEq x hx v]
    simpa only [← mul_assoc, show H x * (H x)ᴴ = 1 from hHu x hx, one_mul]
  change fderiv ℝ (fun y ↦ H y * Gstar y) x v = 0
  calc
    _ = H x * fderiv ℝ Gstar x v + fderiv ℝ H x v * Gstar x :=
      congrArg (fun L : R4 →L[ℝ] Mat ↦ L v) (fderiv_fun_mul' (hHd x) (hGsd x))
    _ = 0 := by rw [hstar, hdiffH, mul_neg, mul_assoc (H x), neg_add_cancel]
private theorem radial_smul_pos (r : ℝ) (hr : 0 < r) (x : R4) :
    radial (r • x) = radial x := by
  unfold radial scale
  rw [sq_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, smul_smul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

private theorem q_lift_radial {x : R4} (hx : liftSphere x ∈ U) :
    q (liftSphere x) = radial x := by
  calc
    q (liftSphere x) = radial (project (liftSphere x)) := q_radial (subset_closure hx)
    _ = radial ((2 / (1 + sq x)) • x) := congrArg radial (project_lift x)
    _ = radial x := radial_smul_pos _ (div_pos (by norm_num) (by linarith [sq_nonneg' x])) _

private theorem pullback_entry_lift (a : S4 → SU 2) (T : Set S4) (hT : IsOpen T)
    {x : R4} (hx : liftSphere x ∈ T) (v : R4)
    (ha : ∀ i j : Fin 2, MDifferentiableAt (BaseModel 4) 𝓘(ℝ, ℂ)
       (fun p ↦ (a p).val i j) (liftSphere x))
    (hs : DifferentiableAt ℝ (fun y ↦ (a (liftSphere y)).val : R4 → Mat) x) :
    pullbackForm T a (liftSphere x) 0 (mfderiv 𝓘(ℝ, R4) (BaseModel 4) liftSphere x v) =
      (a (liftSphere x)).valᴴ * fderiv ℝ (fun y ↦ (a (liftSphere y)).val : R4 → Mat) x v := by
  simp only [pullbackForm, mul_zero, zero_mul, zero_add, inv_val]
  congr 1
  ext i j
  change mfderivWithin (BaseModel 4) 𝓘(ℝ, ℂ) (fun p ↦ (a p).val i j) T (liftSphere x) _ = _
  rw [mfderivWithin_of_mem_nhds (hT.mem_nhds hx)]
  calc
    _ = mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℂ)
        ((fun p : S4 ↦ (a p).val i j) ∘ liftSphere) x v :=
      (mfderiv_comp_apply x (ha i j) (lift_smooth.mdifferentiableAt (by simp)) v).symm
    _ = _ := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (coeff i j ∘ (fun y ↦ (a (liftSphere y)).val)) x v = _
      exact congrArg (fun L : R4 →L[ℝ] ℂ ↦ L v)
        (((coeff i j).hasFDerivAt.comp x hs.hasFDerivAt).fderiv)

private theorem contradiction_of_global (W : Set S4) (gLocal : GaugeOn bundle W)
    (gGlobal : GaugeOn bundle univ) (hW : IsOpen W) (hDW : D ⊆ W) (hWU : W ⊆ U)
    (hAgree : ∀ i p, p ∈ bundle.patch i ∩ W → gLocal.value i p = gGlobal.value i p)
    (hgLocal : ConjugatesOn gLocal W connZero connGauge) : False := by
  let i : bundle.Index := PUnit.unit
  let H (x : R4) : Mat := (gGlobal.value i (liftSphere x)).val
  let G (x : R4) : Mat := quat (q (liftSphere x))
  have hG : ContDiff ℝ ∞ G :=
    (quatCLM.contDiff.contMDiff.comp (q_smooth.comp lift_smooth)).contDiff
  have hGlobal (row col : Fin 2) : ContMDiff (BaseModel 4) 𝓘(ℝ, ℂ) ∞
      (fun p ↦ (gGlobal.value i p).val row col) := by
    apply contMDiffOn_univ.mp
    simpa [bundle] using gGlobal.smooth_value i row col
  have hH : ContDiff ℝ ∞ H :=
    matrix_smooth fun row col ↦ ((hGlobal row col).comp lift_smooth).contDiff
  let V : Set R4 := liftSphere ⁻¹' W
  have hVo : IsOpen V := hW.preimage lift_smooth.continuous
  have hQV : frontier Q ⊆ V := fun x hx ↦ hDW ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀⟩ := frontier_connect.nonempty
  let V₀ := connectedComponentIn V x₀
  have hV₀o : IsOpen V₀ := hVo.connectedComponentIn
  have hV₀V : V₀ ⊆ V := connectedComponentIn_subset V x₀
  have hQV₀ : frontier Q ⊆ V₀ := frontier_connect.isPreconnected.subset_connectedComponentIn hx₀ hQV
  have hV₀U {x : R4} (hx : x ∈ V₀) : liftSphere x ∈ U := hWU (hV₀V hx)
  have hGval {x : R4} (hx : x ∈ V₀) : G x = (gaugeVal (liftSphere x)).val :=
    (gaugeVal_eq (subset_closure (hV₀U hx))).symm
  have hEq (x : R4) (hx : x ∈ V₀) (v : R4) :
      (G x)ᴴ * fderiv ℝ G x v = (H x)ᴴ * fderiv ℝ H x v := by
    let p := liftSphere x
    let w := mfderiv 𝓘(ℝ, R4) (BaseModel 4) liftSphere x v
    have hpW : p ∈ W := hV₀V hx
    have hpU : p ∈ U := hV₀U hx
    have h₁ := gauge_conjugates.2 i p ⟨mem_univ _, hpU⟩ w
    have h₂ := hgLocal.2 i p ⟨mem_univ _, hpW⟩ w
    change pullbackForm (univ ∩ U) gaugeVal p 0 w = _ at h₁
    change pullbackForm (univ ∩ W) (gLocal.value i) p 0 w = _ at h₂
    simp only [univ_inter] at h₁ h₂
    have hUW : pullbackForm U gaugeVal p 0 w = pullbackForm W (gLocal.value i) p 0 w :=
      h₁.trans h₂.symm
    have hreplace : pullbackForm W (gLocal.value i) p 0 w =
        pullbackForm W (gGlobal.value i) p 0 w := by
      unfold pullbackForm
      rw [hAgree i p ⟨mem_univ _, hpW⟩]
      congr 2
      ext row col
      exact congrArg (fun L : TangentSpace (BaseModel 4) p →L[ℝ] ℂ ↦ L w)
        (mfderivWithin_congr_of_mem (fun y hy ↦
          congrArg (fun a : SU 2 ↦ a.val row col) (hAgree i y ⟨mem_univ _, hy⟩)) hpW)
    have hGa : ∀ row col : Fin 2,
        MDifferentiableAt (BaseModel 4) 𝓘(ℝ, ℂ) (fun y ↦ (gaugeVal y).val row col) p := by
      intro row col
      have hh := (gauge.smooth_value i row col) p
        (show p ∈ bundle.patch i ∩ closure U from ⟨mem_univ _, subset_closure hpU⟩)
      have hnhds : bundle.patch i ∩ closure U ∈ 𝓝 p :=
        mem_of_superset (isOpen_U.mem_nhds hpU) (fun y hy ↦ ⟨mem_univ _, subset_closure hy⟩)
      exact (hh.contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hGE : (fun y ↦ (gaugeVal (liftSphere y)).val : R4 → Mat) =ᶠ[𝓝 x] G := by
      filter_upwards [hV₀o.mem_nhds hx] with y hy
      exact (hGval hy).symm
    have hGd := hGE.differentiableAt_iff.mpr (hG.differentiable (by simp) x)
    calc
      _ = (gaugeVal p).valᴴ * fderiv ℝ (fun y ↦ (gaugeVal (liftSphere y)).val) x v :=
        congrArg₂ (fun A B : Mat ↦ Aᴴ * B) (hGval hx)
          (congrArg (fun L : R4 →L[ℝ] Mat ↦ L v) hGE.fderiv_eq.symm)
      _ = pullbackForm U gaugeVal p 0 w := (pullback_entry_lift gaugeVal U isOpen_U hpU v hGa hGd).symm
      _ = pullbackForm W (gGlobal.value i) p 0 w := hUW.trans hreplace
      _ = _ := pullback_entry_lift (gGlobal.value i) W hW hpW v
        (fun row col ↦ (hGlobal row col).mdifferentiableAt (by simp))
        (hH.differentiable (by simp) x)

  obtain ⟨C, hC⟩ := matrix_ratio_const V₀ hV₀o isPreconnected_connectedComponentIn
    G H hG hH
    (fun x hx ↦ by rw [hGval hx]; exact ⟨su_mul_conj _, su_conj_mul _⟩)
    (fun _ _ ↦ su_mul_conj _) hEq
  let c := gGlobal.value i (liftSphere x₀) * (gaugeVal (liftSphere x₀))⁻¹
  have hc : c.val = C := by
    change H x₀ * ((gaugeVal (liftSphere x₀))⁻¹).val = C
    rw [inv_val, ← hGval (hQV₀ hx₀)]
    exact hC x₀ (hQV₀ hx₀)
  let F (x : R4) : R4 := extract ((c⁻¹) * (gGlobal.value i (liftSphere x))).val
  have hF : ContDiff ℝ ∞ F := extract_smooth.comp (contDiff_const.mul hH)
  refine no_radial_fill F hF (fun x ↦ sq_extract _) ?_
  intro x hx
  filter_upwards [hV₀o.mem_nhds (hQV₀ hx)] with y hy
  have hmul := congrArg (fun A : Mat ↦ (c⁻¹).val * A * G y) (hC y hy)
  have huu : (G y)ᴴ * G y = 1 := by rw [hGval hy]; exact su_conj_mul _
  have hcc : (c⁻¹).val * c.val = 1 := by rw [inv_val]; exact su_conj_mul c
  rw [← hc, mul_assoc ((c⁻¹).val), mul_assoc (H y), huu, mul_one, hcc, one_mul] at hmul
  change extract ((c⁻¹).val * H y) = radial y
  rw [hmul]
  exact (extract_quat _).trans (q_lift_radial (hV₀U hy))

end GaugeCounterexample

open GaugeCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489722.main) := by
  intro h
  obtain ⟨W, gLocal, gGlobal, hW, hDW, hWU, hAgree, hLocal⟩ :=
    @h 4 2 (ULift Sphere4) inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance bundle D U D_compact.isClosed D_compact isOpen_U D_subset_U
      connZero connGauge gauge gauge_conjugates
  exact contradiction_of_global W gLocal gGlobal hW hDW hWU hAgree hLocal
