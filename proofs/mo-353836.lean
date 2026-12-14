import OMAStatements.S_mo_353836

/- Crux. For every finite-dimensional real normed space E, every smooth function
a : E → ℝ, and every c : E, there is a smooth map A : E → (E →L[ℝ] ℝ)
such that A c = fderiv ℝ a c and for every z : E, a z - a c = A z (z - c).
In chart coordinates this factors a smooth function vanishing at c through the
coordinate differences, so a derivation at c is determined by those coordinates. -/

open Bundle TopologicalSpace Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Interval BigOperators

namespace OMA.JetProof

universe u

private theorem smooth_integral {D B : Type u}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (G : D × ℝ → B) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => ∫ t in Icc (0 : ℝ) 1, G (x, t)) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have smoothDeriv {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (G : D × ℝ → B) (hG : ContDiff ℝ ∞ G) :
      ContDiff ℝ ∞ (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ D ℝ)) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
    exact hd.clm_comp contDiff_const
  have derivIntegral {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (G : D × ℝ → B) (hG : ContDiff ℝ ∞ G) (x : D) :
      HasFDerivAt (fun y => ∫ t, G (y, t) ∂μ)
        (∫ t, (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ D ℝ) ∂μ) x := by
    let G' := fun p : D × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ D ℝ)
    have hG' : Continuous G' := (smoothDeriv G hG).continuous
    have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x 1).prod isCompact_Icc
    obtain ⟨p, hp, hbound⟩ := hK.exists_isMaxOn
      ⟨(x, 0), Metric.mem_closedBall_self zero_le_one, left_mem_Icc.mpr zero_le_one⟩
      hG'.norm.continuousOn
    have hmeas (y : D) : Continuous (fun t : ℝ => G (y, t)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.closedBall x 1) (bound := fun _ => ‖G' p‖)
      (Metric.closedBall_mem_nhds x zero_lt_one)
    · exact Eventually.of_forall fun y => (hmeas y).aestronglyMeasurable
    · exact (hmeas x).continuousOn.integrableOn_compact isCompact_Icc
    · exact (hG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc]
        with t ht y hy
      exact hbound ⟨hy, ht⟩
    · exact integrable_const _
    · exact ae_of_all _ fun t y _ => by
        have h₀ : HasFDerivAt (fun z : D => (z, t)) (ContinuousLinearMap.inl ℝ D ℝ) y := by
          have h := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y)
          have he : ContinuousLinearMap.inl ℝ D ℝ =
              (ContinuousLinearMap.id ℝ D).prod (0 : D →L[ℝ] ℝ) := by
            apply ContinuousLinearMap.ext
            intro z
            rfl
          rw [he]
          exact h
        exact ((hG.differentiable (by simp) (y, t)).hasFDerivAt.comp y h₀)
  rw [contDiff_infty]
  intro n
  induction n generalizing B with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun x => (derivIntegral G hG x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivIntegral G hG x).differentiableAt, by simp, ?_⟩
    have h : fderiv ℝ (fun y => ∫ t, G (y, t) ∂μ) =
        fun y => ∫ t, (fderiv ℝ G (y, t)).comp (ContinuousLinearMap.inl ℝ D ℝ) ∂μ :=
      funext fun x => (derivIntegral G hG x).fderiv
    rw [h]
    exact ih _ (smoothDeriv G hG)

private theorem smooth_factor {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (a : D → ℝ) (ha : ContDiff ℝ ∞ a) (c : D) :
    ∃ A : D → D →L[ℝ] ℝ, ContDiff ℝ ∞ A ∧ A c = fderiv ℝ a c ∧
      ∀ z, a z - a c = A z (z - c) := by
  let G (p : D × ℝ) := fderiv ℝ a (c + p.2 • (p.1 - c))
  have hG : ContDiff ℝ ∞ G :=
    (ha.fderiv_right (by simp)).comp
      (contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const)))
  refine ⟨fun z => ∫ t in Icc (0 : ℝ) 1, G (z, t), smooth_integral G hG, ?_, ?_⟩
  · simp [G, Real.volume_Icc]
  intro z
  let L := ContinuousLinearMap.apply ℝ ℝ (z - c)
  have hint : IntegrableOn (fun t => G (z, t)) (Icc (0 : ℝ) 1) :=
    (hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  change a z - a c = L (∫ t in Icc (0 : ℝ) 1, G (z, t))
  rw [← L.integral_comp_comm hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (a := 0) (b := 1) (by norm_num)]
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a (c + t • (z - c))) (G (z, t) (z - c)) t := by
    intro t
    have ht : HasDerivAt (fun t : ℝ => c + t • (z - c)) (z - c) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - c)).const_add c
    exact ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht)
  have hi : IntervalIntegrable (fun t => G (z, t) (z - c)) volume 0 1 :=
    (L.continuous.comp (hG.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  change a z - a c = ∫ t in (0 : ℝ)..1, G (z, t) (z - c)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t) hi]
  simp

open OMA.S_mo_353836

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]
  [IsManifold (𝓘(ℝ, E)) ∞ X] [IsManifold (𝓘(ℝ, F)) ∞ Y]
  (f : SmoothMap E F X Y)

private theorem deriv_subtype {U : Opens X} (x : U) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (Subtype.val : U → X) x =
      ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) (Subtype.val : U → X) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,E)) (n := ∞)).mdifferentiable (by simp) x
  unfold mfderiv
  simp only [hd, if_true, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  apply HasFDerivAt.fderiv
  apply (hasFDerivAt_id _).congr_of_eventuallyEq
  have hs := U.chartAt_subtype_val_symm_eventuallyEq (x := x) (H := E)
  have ht : (chartAt E x.val).target ∈ 𝓝 (chartAt E x.val x.val) :=
    (chartAt E x.val).open_target.mem_nhds ((chartAt E x.val).map_source (mem_chart_source E x.val))
  change writtenInExtChartAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) x Subtype.val =ᶠ[𝓝 (chartAt E x.val x.val)] id
  filter_upwards [hs, ht] with y hy hy'
  change chartAt E x.val (((chartAt E x).symm y : U) : X) = y
  rw [← show (chartAt E x.val).symm y = (((chartAt E x).symm y : U) : X) from hy]
  exact (chartAt E x.val).right_inv hy'

private theorem deriv_restrict {U V : Opens X} {a : V → ℝ}
    (ha : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ a) (h : U ≤ V) (x : U) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (a ∘ Opens.inclusion h) x =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) a (Opens.inclusion h x) := by
  have hi := (contMDiff_inclusion (I := 𝓘(ℝ,E)) (n := ∞) h).mdifferentiable (by simp) x
  have hv := (contMDiff_subtype_val (U := V) (I := 𝓘(ℝ,E)) (n := ∞)).mdifferentiable
    (by simp) (Opens.inclusion h x)
  have he := mfderiv_comp x hv hi
  change _ = (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (Subtype.val : V → X) _).comp _ at he
  rw [deriv_subtype] at he
  change _ = (ContinuousLinearMap.id ℝ E).comp
    (show E →L[ℝ] E from mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (Opens.inclusion h) x) at he
  rw [ContinuousLinearMap.id_comp] at he
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (Subtype.val : U → X) x = _ at he
  rw [deriv_subtype] at he
  rw [mfderiv_comp x (ha.mdifferentiable (by simp) _) hi]
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun w : E => mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a (Opens.inclusion h x) w)
    (congrArg (fun L : E →L[ℝ] E => L v) he).symm

private theorem smooth_eval_deriv {D HD Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace HD] {I : ModelWithCorners ℝ D HD}
    [TopologicalSpace Z] [ChartedSpace HD Z] {U : Opens X} {a : U → ℝ}
    (ha : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ a)
    {L : Z → TangentBundle (𝓘(ℝ, E)) X}
    (hL : ContMDiff I (𝓘(ℝ, E)).tangent ∞ L)
    (hU : ∀ z, (L z).proj ∈ U) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (fun z => mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) a ⟨(L z).proj, hU z⟩ (L z).snd) := by
  classical
  let b : X → ℝ := fun x => if hx : x ∈ U then a ⟨x, hx⟩ else 0
  have hab : (fun x : U => b x.val) = a := funext fun x => dif_pos x.property
  have hb (x : U) : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ b x.val := by
    apply contMDiffAt_subtype_iff.mp
    rw [hab]
    exact ha x
  have hbon : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ b U :=
    fun x hx => (hb ⟨x, hx⟩).contMDiffWithinAt
  have ht := hbon.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (U.isOpen.uniqueMDiffOn (I := 𝓘(ℝ,E)))
  have ht' : ContMDiff I (𝓘(ℝ,ℝ)).tangent ∞
      (tangentMapWithin (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) b U ∘ L) := by
    rw [← contMDiffOn_univ]
    exact ht.comp hL.contMDiffOn (fun z _ => hU z)
  apply ((contMDiff_snd_tangentBundle_modelSpace ℝ (𝓘(ℝ,ℝ))).comp ht').congr
  intro z
  let x : U := ⟨(L z).proj, hU z⟩
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a x (L z).snd =
    mfderivWithin (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) b U x.val (L z).snd
  rw [mfderivWithin_of_mem_nhds (U.isOpen.mem_nhds x.property), ← hab]
  change (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (b ∘ Subtype.val) x) _ = _
  rw [mfderiv_comp x ((hb x).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,E)) (n := ∞)).mdifferentiable (by simp) x),
    deriv_subtype]
  rfl

private theorem jets_ext {U : Opens X} {a b : JetSections f U}
    (h₀ : ∀ x, scalar f a x = scalar f b x)
    (h₁ : ∀ x v, linear f a x v = linear f b x v) : a = b := by
  apply Subtype.ext
  funext x
  exact TrivSqZeroExt.ext (h₀ x) (ContinuousLinearMap.ext (h₁ x))

private noncomputable def scalarJet {U : Opens X} (a : U → ℝ)
    (ha : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ a) : JetSections f U :=
  ⟨fun x => ⟨a x, 0⟩, ha, contMDiff_const⟩

private noncomputable def pureJet {U : Opens X}
    (b : ∀ x : U, TangentSpace (𝓘(ℝ, F)) (f x.val) →L[ℝ] ℝ)
    (hb : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) (𝓘(ℝ,ℝ)) ∞
      (fun p : tangentOver f U => b (tangentBase f U p) p.val.snd)) : JetSections f U :=
  ⟨fun x => ⟨0, b x⟩, contMDiff_const, hb⟩

private noncomputable def dScalar {U : Opens X} (a : JetSections f U) (x : U) :
    E →L[ℝ] ℝ := mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (scalar f a) x

private theorem deriv_add {U : Opens X} (a b : JetSections f U) (x : U) :
    dScalar f (a + b) x = dScalar f a x + dScalar f b x := by
  exact (((a.property.1 x).mdifferentiableAt (by simp)).hasMFDerivAt.add
    ((b.property.1 x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

private theorem deriv_mul {U : Opens X} (a b : JetSections f U) (x : U) :
    dScalar f (a * b) x = scalar f a x • dScalar f b x + scalar f b x • dScalar f a x := by
  exact (((a.property.1 x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    ((b.property.1 x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

private noncomputable def shift {U : Opens X} (H : EhresmannConnection f)
    (t : ℝ) (s : JetSections f U) : JetSections f U := by
  refine ⟨fun x => ⟨scalar f s x,
    linear f s x + t • (dScalar f s x).comp (H.lift x.val)⟩,
    s.property.1, ?_⟩
  have hh := H.smooth.comp (contMDiff_subtype_val (U := tangentOver f U))
  exact s.property.2.add (contMDiff_const.mul
    (smooth_eval_deriv s.property.1 hh (fun p : tangentOver f U => p.property)))

private noncomputable def shiftEquiv (H : EhresmannConnection f) (U : Opens X) :
    JetSections f U ≃+* JetSections f U where
  toFun := shift f H 1
  invFun := shift f H (-1)
  left_inv s := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    change linear f s x v + 1 * scalarDerivative f s x (H.lift _ v) +
      (-1) * scalarDerivative f s x (H.lift _ v) = _
    ring
  right_inv s := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    change linear f s x v + (-1) * scalarDerivative f s x (H.lift _ v) +
      1 * scalarDerivative f s x (H.lift _ v) = _
    ring
  map_add' a b := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    change (_ : ℝ) + 1 * scalarDerivative f (a + b) x (H.lift _ v) =
      (linear f a x v + 1 * scalarDerivative f a x (H.lift _ v)) +
      (linear f b x v + 1 * scalarDerivative f b x (H.lift _ v))
    have hd := congrArg (fun L : E →L[ℝ] ℝ => L (H.lift _ v)) (deriv_add f a b x)
    change dScalar f (a + b) x (H.lift _ v) =
      dScalar f a x (H.lift _ v) + dScalar f b x (H.lift _ v) at hd
    change (linear f a x v + linear f b x v) + 1 * dScalar f (a + b) x (H.lift _ v) =
      (linear f a x v + 1 * dScalar f a x (H.lift _ v)) +
      (linear f b x v + 1 * dScalar f b x (H.lift _ v))
    rw [hd]
    ring
  map_mul' a b := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    change ((a.val x * b.val x).snd) v + 1 * scalarDerivative f (a * b) x (H.lift _ v) =
      (((shift f H 1 a).val x * (shift f H 1 b).val x).snd) v
    have hd := congrArg (fun L : E →L[ℝ] ℝ => L (H.lift _ v)) (deriv_mul f a b x)
    change dScalar f (a * b) x (H.lift _ v) =
      scalar f a x * dScalar f b x (H.lift _ v) + scalar f b x * dScalar f a x (H.lift _ v) at hd
    simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    change scalar f a x * linear f b x v + scalar f b x * linear f a x v +
      1 * dScalar f (a * b) x (H.lift _ v) =
      scalar f a x * (linear f b x v + 1 * dScalar f b x (H.lift _ v)) +
      scalar f b x * (linear f a x v + 1 * dScalar f a x (H.lift _ v))
    rw [hd]
    ring

private noncomputable def baseMap {U : Opens X} {V : Opens Y} (h : ∀ x : U, f x.val ∈ V) :
    U → V := fun x => ⟨f x.val, h x⟩

private theorem smooth_baseMap {U : Opens X} {V : Opens Y} (h : ∀ x : U, f x.val ∈ V) :
    ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,F)) ∞ (baseMap f h) :=
  (ContMDiff.subtypeVal_comp_iff V _).mp (f.contMDiff.comp contMDiff_subtype_val)

private theorem deriv_baseMap {U : Opens X} {V : Opens Y}
    (h : ∀ x : U, f x.val ∈ V) (x : U) :
    (show E →L[ℝ] F from mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F)) (baseMap f h) x) =
      mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F)) f x.val := by
  have hb := (smooth_baseMap f h).mdifferentiable (by simp) x
  have hu := (contMDiff_subtype_val (U := U) (I := 𝓘(ℝ,E)) (n := ∞)).mdifferentiable (by simp) x
  have hv := (contMDiff_subtype_val (U := V) (I := 𝓘(ℝ,F)) (n := ∞)).mdifferentiable
    (by simp) (baseMap f h x)
  have h₁ := mfderiv_comp x hv hb
  have h₂ := mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) x.val) hu
  rw [deriv_subtype] at h₁ h₂
  ext w
  exact (congrArg (fun L : E →L[ℝ] F => L w) h₁).symm.trans
    (congrArg (fun L : E →L[ℝ] F => L w) h₂)

private theorem deriv_pull_scalar {U : Opens X} {V : Opens Y}
    (h : ∀ x : U, f x.val ∈ V) {a : V → ℝ}
    (ha : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) ∞ a) (x : U) (w : E) :
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (a ∘ baseMap f h) x w =
      mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) a (baseMap f h x)
        (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F)) f x.val w) := by
  rw [mfderiv_comp x (ha.mdifferentiable (by simp) _) ((smooth_baseMap f h).mdifferentiable
    (by simp) x)]
  change mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) a (baseMap f h x)
    (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F)) (baseMap f h) x w) = _
  congr 1
  exact congrArg (fun L : E →L[ℝ] F => L w) (deriv_baseMap f h x)

private noncomputable def toGroth (H : EhresmannConnection f) : GrothendieckConnection f where
  transport := shiftEquiv f H
  restriction U V h s := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    change linear f s (Opens.inclusion h x) v +
        1 * scalarDerivative f s (Opens.inclusion h x) (H.lift x.val v) =
      linear f s (Opens.inclusion h x) v +
        1 * scalarDerivative f (restrictJets f h s) x (H.lift x.val v)
    have he := deriv_restrict s.property.1 h x
    exact congrArg (fun L : E →L[ℝ] ℝ => linear f s (Opens.inclusion h x) v +
      1 * L (H.lift x.val v)) he.symm
  diagonal _ _ _ := rfl
  overBase U V h b s hs x v := by
    have hs' : scalar f s = scalar _ b ∘ baseMap f h := funext fun y => (hs y).1
    change linear f s x v + 1 * scalarDerivative f s x (H.lift x.val v) = _
    rw [(hs x).2]
    unfold scalarDerivative
    rw [hs']
    have hd := deriv_pull_scalar f h (a := scalar _ b) b.property.1 x (H.lift x.val v)
    rw [hd, H.splitting]
    change linear _ b (baseMap f h x) v - scalarDerivative _ b (baseMap f h x) v +
      1 * scalarDerivative _ b (baseMap f h x) v = linear _ b (baseMap f h x) v
    ring

private noncomputable def scalarRing (U : Opens X) :
    C^∞⟮𝓘(ℝ,E), U; ℝ⟯ →+* JetSections f U where
  toFun a := scalarJet f a a.contMDiff
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    change (0 : ℝ) = 0 + 0
    ring
  map_mul' a b := by
    refine jets_ext f (fun _ => ?_) ?_
    · rfl
    intro x v
    let aa : TrivSqZeroExt ℝ (F →L[ℝ] ℝ) := ⟨a x, 0⟩
    let bb : TrivSqZeroExt ℝ (F →L[ℝ] ℝ) := ⟨b x, 0⟩
    change (0 : ℝ) = (aa * bb).snd v
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    change (0 : ℝ) = a x * 0 + b x * 0
    ring

private noncomputable def delta (G : GrothendieckConnection f) (U : Opens X) (x : U) :
    C^∞⟮𝓘(ℝ,E), U; ℝ⟯ →+ (F →L[ℝ] ℝ) where
  toFun a := linear f (G.transport U (scalarRing f U a)) x
  map_zero' := by
    change linear f (G.transport U (scalarRing f U 0)) x = _
    rw [(scalarRing f U).map_zero, (G.transport U).map_zero]
    rfl
  map_add' a b := by
    change linear f (G.transport U (scalarRing f U (a + b))) x = _
    rw [(scalarRing f U).map_add, (G.transport U).map_add]
    rfl

private theorem delta_mul (G : GrothendieckConnection f) {U : Opens X} (x : U)
    (a b : C^∞⟮𝓘(ℝ,E), U; ℝ⟯) (v : F) :
    delta f G U x (a * b) v = a x * delta f G U x b v + b x * delta f G U x a v := by
  change linear f (G.transport U (scalarRing f U (a * b))) x v = _
  rw [map_mul, map_mul]
  change ((G.transport U (scalarRing f U a)).val x *
      (G.transport U (scalarRing f U b)).val x).snd v = _
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
  change scalar f (G.transport U (scalarRing f U a)) x * delta f G U x b v +
      scalar f (G.transport U (scalarRing f U b)) x * delta f G U x a v = _
  rw [G.diagonal, G.diagonal]
  rfl

private theorem delta_const (G : GrothendieckConnection f) {U : Opens X} (x : U) (r : ℝ) :
    delta f G U x (ContMDiffMap.const r) = 0 := by
  let V : Opens Y := ⊤
  let b : JetSections (ContMDiffMap.id (I := 𝓘(ℝ,F)) (M := Y)) V :=
    scalarRing _ V (ContMDiffMap.const r)
  have hb (y : V) (v : F) : scalarDerivative _ b y v = 0 := by
    unfold scalarDerivative
    change mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) (fun _ : V => r) y v = 0
    rw [mfderiv_const]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  let h : ∀ y : U, f y.val ∈ V := fun _ => trivial
  apply G.overBase U V h b (scalarRing f U (ContMDiffMap.const r)) _ x v
  intro y
  refine ⟨rfl, fun w => ?_⟩
  change (0 : ℝ) = 0 - scalarDerivative _ b (baseMap f h y) w
  exact (sub_eq_zero.mpr (hb (baseMap f h y) (show F from w)).symm).symm

private noncomputable def restrictFunction {U V : Opens X} (h : U ≤ V)
    (a : C^∞⟮𝓘(ℝ,E), V; ℝ⟯) : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ :=
  ⟨a ∘ Opens.inclusion h, a.contMDiff.comp (contMDiff_inclusion h)⟩

private theorem delta_restrict (G : GrothendieckConnection f) {U V : Opens X} (h : U ≤ V)
    (a : C^∞⟮𝓘(ℝ,E), V; ℝ⟯) (x : U) :
    delta f G U x (restrictFunction h a) = delta f G V (Opens.inclusion h x) a := by
  exact (congrArg (fun s : JetSections f U => linear f s x)
    (G.restriction U V h (scalarRing f V a))).symm

section Coordinates

variable [FiniteDimensional ℝ E]

private noncomputable def coordLinear (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)

private noncomputable def coordinate {U : Opens X} (k : C^∞⟮𝓘(ℝ,E), U; 𝓘(ℝ,E), E⟯)
    (i : Fin (Module.finrank ℝ E)) : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ :=
  ⟨coordLinear i ∘ k, (coordLinear i).contDiff.contMDiff.comp k.contMDiff⟩

private noncomputable def coordinateVector (G : GrothendieckConnection f) {U : Opens X}
    (k : C^∞⟮𝓘(ℝ,E), U; 𝓘(ℝ,E), E⟯) (x : U) : F →L[ℝ] E :=
  ∑ i, (delta f G U x (coordinate k i)).smulRight (Module.finBasis ℝ E i)

private theorem delta_comp (G : GrothendieckConnection f) {U : Opens X}
    (k : C^∞⟮𝓘(ℝ,E), U; 𝓘(ℝ,E), E⟯) (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (x : U) (v : F) :
    delta f G U x ⟨a ∘ k, ha.contMDiff.comp k.contMDiff⟩ v =
      fderiv ℝ a (k x) (coordinateVector f G k x v) := by
  classical
  let e := Module.finBasis ℝ E
  obtain ⟨A, hA, hAc, hfactor⟩ := smooth_factor a ha (k x)
  let coeff (i : Fin (Module.finrank ℝ E)) : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ :=
    ⟨fun y => A (k y) (e i),
      ((hA.comp (contDiff_id)).clm_apply contDiff_const).contMDiff.comp k.contMDiff⟩
  let diff (i : Fin (Module.finrank ℝ E)) := coordinate k i - ContMDiffMap.const (coordinate k i x)
  have hsum (y : U) : ∑ i, diff i y • e i = k y - k x := by
    calc
      _ = ∑ i, e.repr (k y - k x) i • e i := by
        apply Finset.sum_congr rfl
        intro i _
        change (e.coord i (k y) - e.coord i (k x)) • e i = e.repr (k y - k x) i • e i
        rw [← e.coord_apply, map_sub]
      _ = _ := e.sum_repr _
  have heq : (⟨a ∘ k, ha.contMDiff.comp k.contMDiff⟩ : C^∞⟮𝓘(ℝ,E), U; ℝ⟯) =
      ContMDiffMap.const (a (k x)) + ∑ i, diff i * coeff i := by
    ext y
    change a (k y) = a (k x) + ((∑ i, diff i * coeff i : C^∞⟮𝓘(ℝ,E), U; ℝ⟯) y)
    rw [show ((∑ i, diff i * coeff i : C^∞⟮𝓘(ℝ,E), U; ℝ⟯) y) =
        ∑ i, diff i y * A (k y) (e i) from map_sum (ContMDiffMap.evalRingHom y) _ _]
    have hh := hfactor (k y)
    rw [← hsum y, map_sum] at hh
    simpa only [map_smul, smul_eq_mul, sub_eq_iff_eq_add, add_comm] using hh
  let D : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ →+ ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ v).toAddMonoidHom).comp (delta f G U x)
  change D _ = _
  calc
    _ = ∑ i, D (diff i * coeff i) := by
      have hz : D (ContMDiffMap.const (a (k x))) = 0 :=
        congrArg (fun L : F →L[ℝ] ℝ => L v) (delta_const f G x (a (k x)))
      exact (congrArg D heq).trans ((D.map_add _ _).trans
        ((congrArg₂ (· + ·) hz (map_sum D _ _)).trans (zero_add _)))
    _ = _ := ?_
  unfold coordinateVector
  simp only [ContinuousLinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change delta f G U x (diff i * coeff i) v = _
  rw [delta_mul]
  have hd : diff i x = 0 := sub_self _
  have hδ : delta f G U x (diff i) = delta f G U x (coordinate k i) := by
    unfold diff
    rw [(delta f G U x).map_sub, delta_const, sub_zero]
  rw [hd, zero_mul, zero_add, hδ]
  change A (k x) (e i) * delta f G U x (coordinate k i) v =
    fderiv ℝ a (k x) (delta f G U x (coordinate k i) v • e i)
  rw [hAc, map_smul, smul_eq_mul, mul_comm]

end Coordinates

private noncomputable def chartOpen (q : X) : Opens X :=
  ⟨(chartAt E q).source, (chartAt E q).open_source⟩

private theorem center_mem_chart (q : X) : q ∈ chartOpen (E := E) q :=
  mem_chart_source E q

private theorem smooth_chartAt (q y : X) (hy : y ∈ chartOpen (E := E) q) :
    ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (extChartAt (𝓘(ℝ,E)) q) y :=
  contMDiffOn_extChartAt.contMDiffAt ((chartAt E q).open_source.mem_nhds hy)

private noncomputable def chartMap (q : X) :
    C^∞⟮𝓘(ℝ,E), chartOpen (E := E) q; 𝓘(ℝ,E), E⟯ :=
  ⟨fun y => extChartAt (𝓘(ℝ,E)) q y.val,
    fun y => contMDiffAt_subtype_iff.mpr (smooth_chartAt (E := E) q y.val y.property)⟩

private noncomputable def chartEquiv (q : X) (y : chartOpen (E := E) q) : E ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace (𝓘(ℝ,E))) q).continuousLinearEquivAt ℝ y.val y.property

private theorem deriv_chartMap (q : X) (y : chartOpen (E := E) q) (w : E) :
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (chartMap (E := E) q) y w = chartEquiv (E := E) q y w := by
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) ((extChartAt (𝓘(ℝ,E)) q) ∘ Subtype.val) y w = _
  rw [mfderiv_comp y ((smooth_chartAt (E := E) q y.val y.property).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,E)) (n := ∞)).mdifferentiable (by simp) y),
    deriv_subtype]
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (extChartAt (𝓘(ℝ,E)) q) y.val w =
    chartEquiv (E := E) q y w
  have hh := TangentBundle.continuousLinearMapAt_trivializationAt
    (I := 𝓘(ℝ,E)) (x₀ := q) (x := y.val) y.property
  rw [← hh]
  exact congrFun (Trivialization.coe_continuousLinearEquivAt_eq _
    (show y.val ∈ (trivializationAt E (TangentSpace (𝓘(ℝ,E))) q).baseSet from y.property)).symm w

private theorem extend_germ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {S : Set D} (hS : IsOpen S) {c : D} (hc : c ∈ S)
    (a : D → ℝ) (ha : ContDiffOn ℝ ∞ a S) :
    ∃ b : D → ℝ, ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 c] a := by
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hc)
  let φ : ContDiffBump c := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨fun z => φ z * a z, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport (φ : D → ℝ)
    · have hz' := Metric.mem_closedBall.mp (φ.tsupport_eq ▸ hz)
      have hzS := hrS (Metric.mem_ball.mpr (show dist z c < r from lt_of_le_of_lt hz' (by dsimp [φ]; linarith)))
      exact φ.contDiff.contDiffAt.mul (ha.contDiffAt (hS.mem_nhds hzS))
    · apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (f := (φ : D → ℝ))).isOpen_compl.mem_nhds hz] with w hw
      rw [image_eq_zero_of_notMem_tsupport (f := (φ : D → ℝ)) hw, zero_mul]
  · filter_upwards [φ.eventuallyEq_one] with z hz
    change φ z = 1 at hz
    rw [hz, one_mul]

section Reconstruction

variable [FiniteDimensional ℝ E]

private theorem germ_in_chart {U : Opens X} (a : C^∞⟮𝓘(ℝ,E), U; ℝ⟯)
    (x : U) (q : X) (hx : x.val ∈ chartOpen (E := E) q) :
    ∃ (W : Opens X) (hU : W ≤ U) (hC : W ≤ chartOpen (E := E) q),
      x.val ∈ W ∧ ∃ (b : E → ℝ), ContDiff ℝ ∞ b ∧
        ∀ z : W, a (Opens.inclusion hU z) = b (chartMap (E := E) q (Opens.inclusion hC z)) := by
  classical
  let e := extChartAt (𝓘(ℝ,E)) q
  have hsource : e.source = (chartOpen (E := E) q : Set X) := extChartAt_source (𝓘(ℝ,E)) q
  have hxe : x.val ∈ e.source := hsource.symm ▸ hx
  let a₀ : X → ℝ := fun z => if hz : z ∈ U then a ⟨z, hz⟩ else 0
  have ha₀ (z : U) : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ a₀ z.val := by
    apply contMDiffAt_subtype_iff.mp
    have h : (fun z : U => a₀ z.val) = ⇑a := funext fun z => dif_pos z.property
    rw [h]
    exact a.contMDiff z
  have ht : e.target ∈ 𝓝 (e x.val) :=
    (isOpen_extChartAt_target (I := 𝓘(ℝ,E)) q).mem_nhds (e.map_source hxe)
  have hsmooth (t : E) (ht : t ∈ e.target) :
      ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ e.symm t :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) q).mem_nhds ht)
  have hu : e.symm ⁻¹' (U : Set X) ∈ 𝓝 (e x.val) :=
    (hsmooth _ (e.map_source hxe)).continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (show e.symm (e x.val) ∈ U by rw [e.left_inv hxe]; exact x.property))
  obtain ⟨S, hS, hSopen, hxS⟩ := mem_nhds_iff.mp (inter_mem ht hu)
  have haS : ContDiffOn ℝ ∞ (a₀ ∘ e.symm) S := by
    intro t hts
    have hts' := hS hts
    exact (contMDiffAt_iff_contDiffAt.mp
      ((ha₀ ⟨e.symm t, hts'.2⟩).comp t (hsmooth t hts'.1))).contDiffWithinAt
  obtain ⟨b, hb, hbe⟩ := extend_germ hSopen hxS (a₀ ∘ e.symm) haS
  have hb' : ∀ᶠ z in 𝓝 x.val, b (e z) = a₀ (e.symm (e z)) :=
    (smooth_chartAt (E := E) q x.val hx).continuousAt.tendsto.eventually hbe
  have hn : {z : X | z ∈ U ∧ z ∈ chartOpen (E := E) q ∧ b (e z) = a₀ (e.symm (e z))} ∈ 𝓝 x.val :=
    inter_mem (U.isOpen.mem_nhds x.property) (inter_mem ((chartOpen (E := E) q).isOpen.mem_nhds hx) hb')
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp hn
  refine ⟨⟨W, hWo⟩, fun z hz => (hW hz).1, fun z hz => (hW hz).2.1, hxW, b, hb, ?_⟩
  intro z
  have hz := hW z.property
  have he := hz.2.2
  have hze : z.val ∈ e.source := hsource.symm ▸ hz.2.1
  rw [e.left_inv hze] at he
  exact (he.trans (dif_pos hz.1)).symm

private noncomputable def localLift (G : GrothendieckConnection f) (q : X)
    (y : chartOpen (E := E) q) : F →L[ℝ] E :=
  (chartEquiv (E := E) q y).symm.toContinuousLinearMap.comp (coordinateVector f G (chartMap (E := E) q) y)

private theorem delta_localLift (G : GrothendieckConnection f) {U : Opens X}
    (a : C^∞⟮𝓘(ℝ,E), U; ℝ⟯) (x : U) (q : X) (hx : x.val ∈ chartOpen (E := E) q) (v : F) :
    delta f G U x a v =
      mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a x (localLift f G q ⟨x.val, hx⟩ v) := by
  obtain ⟨W, hU, hC, hxW, b, hb, hW⟩ := germ_in_chart a x q hx
  let k := chartMap (E := E) q
  let c : C^∞⟮𝓘(ℝ,E), chartOpen (E := E) q; ℝ⟯ := ⟨b ∘ k, hb.contMDiff.comp k.contMDiff⟩
  let z : W := ⟨x.val, hxW⟩
  let y : chartOpen (E := E) q := ⟨x.val, hx⟩
  have he : restrictFunction hU a = restrictFunction hC c := by
    ext w
    exact hW w
  have hδ := congrArg (fun d => delta f G W z d v) he
  rw [delta_restrict f G hU, delta_restrict f G hC] at hδ
  have hd := congrArg (fun d : C^∞⟮𝓘(ℝ,E), W; ℝ⟯ =>
    (show E →L[ℝ] ℝ from mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) d z)) he
  change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (a ∘ Opens.inclusion hU) z =
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (c ∘ Opens.inclusion hC) z at hd
  rw [deriv_restrict a.contMDiff hU, deriv_restrict c.contMDiff hC] at hd
  change delta f G U x a v = delta f G (chartOpen (E := E) q) y c v at hδ
  change (show E →L[ℝ] ℝ from mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a x) =
    mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) c y at hd
  rw [hδ, delta_comp f G k b hb y v]
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L (localLift f G q y v)) hd
  refine Eq.trans ?_ hv.symm
  have hc' : mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) c y =
    (fderiv ℝ b (k y)).comp (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) k y) := by
    change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (b ∘ k) y = _
    rw [mfderiv_comp y ((hb.contMDiff : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ b).mdifferentiable (by simp) _) (k.contMDiff.mdifferentiable (by simp) y),
      mfderiv_eq_fderiv]
    rfl
  rw [hc']
  change fderiv ℝ b (k y) (coordinateVector f G k y v) =
    fderiv ℝ b (k y) (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) k y (localLift f G q y v))
  rw [deriv_chartMap]
  exact congrArg (fderiv ℝ b (k y)) ((chartEquiv (E := E) q y).apply_symm_apply _).symm

end Reconstruction

private theorem chart_test_sep [FiniteDimensional ℝ E] (q : X) (y : chartOpen (E := E) q)
    {u w : E} (h : ∀ a : C^∞⟮𝓘(ℝ,E), chartOpen (E := E) q; ℝ⟯,
      mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a y u = mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a y w) :
    u = w := by
  apply (chartEquiv (E := E) q y).injective
  apply (Module.finBasis ℝ E).repr.injective
  apply Finsupp.ext
  intro i
  have hi (z : E) :
      mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (coordinate (chartMap (E := E) q) i) y z =
        (Module.finBasis ℝ E).repr (chartEquiv (E := E) q y z) i := by
    change mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) (coordLinear i ∘ chartMap (E := E) q) y z = _
    rw [mfderiv_comp y (((coordLinear i).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _)
      ((chartMap (E := E) q).contMDiff.mdifferentiable (by simp) y), mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    change coordLinear i (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (chartMap (E := E) q) y z) = _
    rw [deriv_chartMap]
    rfl
  rw [← hi u, ← hi w]
  exact h _

section Lift

variable [FiniteDimensional ℝ E]

private noncomputable def recoverLift (G : GrothendieckConnection f) (x : X) : F →L[ℝ] E :=
  localLift f G x ⟨x, center_mem_chart (E := E) x⟩

private theorem recoverLift_eq_local (G : GrothendieckConnection f)
    (q : X) (y : chartOpen (E := E) q) : recoverLift f G y.val = localLift f G q y := by
  ext v
  apply chart_test_sep (E := E) q y
  intro a
  exact (delta_localLift f G a y y.val (center_mem_chart (E := E) y.val) v).symm.trans
    (delta_localLift f G a y q y.property v)

private theorem smooth_recoverLift (G : GrothendieckConnection f) :
    ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) (𝓘(ℝ,E)).tangent ∞
      (fun p : PullbackTangent f =>
        (⟨p.proj, recoverLift f G p.proj p.snd⟩ : TangentBundle (𝓘(ℝ,E)) X)) := by
  intro p
  apply contMDiffAt_totalSpace.mpr
  refine ⟨(Bundle.contMDiff_proj (PulledTangent f)) p, ?_⟩
  let q := p.proj
  let U := chartOpen (E := E) q
  let e := trivializationAt E (TangentSpace (𝓘(ℝ,E))) q
  have he : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) (𝓘(ℝ,E)) ∞
      (fun z : tangentOver f U =>
        (e (⟨z.val.proj, recoverLift f G z.val.proj z.val.snd⟩ :
          TangentBundle (𝓘(ℝ,E)) X)).2) := by
    let a (i : Fin (Module.finrank ℝ E)) (z : tangentOver f U) : ℝ :=
      delta f G U (tangentBase f U z) (coordinate (chartMap (E := E) q) i) z.val.snd
    have ha (i : Fin (Module.finrank ℝ E)) :
        ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) (𝓘(ℝ,ℝ)) ∞ (a i) :=
      (G.transport U (scalarRing f U (coordinate (chartMap (E := E) q) i))).property.2
    have hs : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) (𝓘(ℝ,E)) ∞
        (fun z => ∑ i, a i z • Module.finBasis ℝ E i) :=
      ContMDiff.sum (t := Finset.univ) (fun i _ => (ha i).smul contMDiff_const)
    apply hs.congr
    intro z
    let y := tangentBase f U z
    change chartEquiv (E := E) q y (recoverLift f G y.val z.val.snd) =
      ∑ i, delta f G U y (coordinate (chartMap (E := E) q) i) z.val.snd • Module.finBasis ℝ E i
    rw [recoverLift_eq_local f G q y]
    change chartEquiv (E := E) q y ((chartEquiv (E := E) q y).symm
      (coordinateVector f G (chartMap (E := E) q) y z.val.snd)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    let C (i : Fin (Module.finrank ℝ E)) : F →L[ℝ] E :=
      (delta f G U y (coordinate (chartMap (E := E) q) i)).smulRight (Module.finBasis ℝ E i)
    let w : F := z.val.snd
    change (∑ i, C i) w = ∑ i, C i w
    exact map_sum (ContinuousLinearMap.apply ℝ E w) C Finset.univ
  exact (contMDiffAt_subtype_iff (U := tangentOver f U)
    (f := fun z : PullbackTangent f =>
      (e (⟨z.proj, recoverLift f G z.proj z.snd⟩ : TangentBundle (𝓘(ℝ,E)) X)).2)
    (x := ⟨p, center_mem_chart (E := E) q⟩)).mp (he _)

end Lift

private theorem smooth_pullback_lift :
    ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) (𝓘(ℝ,F)).tangent ∞
      (Pullback.lift (⇑f) : PullbackTangent f → TangentBundle (𝓘(ℝ,F)) Y) := by
  intro p
  apply contMDiffAt_totalSpace.mpr
  refine ⟨(f.contMDiff.comp (Bundle.contMDiff_proj (PulledTangent f))) p, ?_⟩
  exact (contMDiffAt_totalSpace.mp (contMDiff_id p : ContMDiffAt
    ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ∞ id p)).2

private noncomputable def derivativeJet {U : Opens X} (a : C^∞⟮𝓘(ℝ,E), U; ℝ⟯) :
    JetSections (ContMDiffMap.id (I := 𝓘(ℝ,E)) (M := X)) U := by
  let g : SmoothMap E E X X := ContMDiffMap.id
  refine ⟨fun x => ⟨a x, mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a x⟩, a.contMDiff, ?_⟩
  exact smooth_eval_deriv a.contMDiff ((smooth_pullback_lift g).comp
    (contMDiff_subtype_val (U := tangentOver g U))) (fun p : tangentOver g U => p.property)

private theorem delta_base (G : GrothendieckConnection f) {U : Opens X} {V : Opens Y}
    (h : ∀ x : U, f x.val ∈ V) (a : C^∞⟮𝓘(ℝ,F), V; ℝ⟯) (x : U) (v : F) :
    delta f G U x ⟨a ∘ baseMap f h, a.contMDiff.comp (smooth_baseMap f h)⟩ v =
      mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) a (baseMap f h x) v := by
  apply G.overBase U V h (derivativeJet a) _ _ x v
  intro y
  refine ⟨rfl, ?_⟩
  intro w
  change (0 : ℝ) =
    mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) a (baseMap f h y) w -
      mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) a (baseMap f h y) w
  exact (sub_self _).symm

section Recover

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private noncomputable def fromGroth (G : GrothendieckConnection f) : EhresmannConnection f where
  lift := recoverLift f G
  smooth := smooth_recoverLift f G
  splitting x v := by
    let V := chartOpen (E := F) (f x)
    let U : Opens X := ⟨f ⁻¹' (V : Set Y), V.isOpen.preimage f.contMDiff.continuous⟩
    let x' : U := ⟨x, center_mem_chart (E := F) (f x)⟩
    let h : ∀ y : U, f y.val ∈ V := fun y => y.property
    apply chart_test_sep (E := F) (f x) (baseMap f h x')
    intro a
    let b : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ := ⟨a ∘ baseMap f h, a.contMDiff.comp (smooth_baseMap f h)⟩
    exact (deriv_pull_scalar f h (a := ⇑a) a.contMDiff x' (recoverLift f G x v)).symm.trans
      ((delta_localLift f G b x' x (center_mem_chart (E := E) x) v).symm.trans (delta_base f G h a x' v))

end Recover

private noncomputable def linearAt {U : Opens X} (x : U) (v : F) :
    JetSections f U →+ ℝ where
  toFun s := linear f s x v
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def scalarAt {U : Opens X} (x : U) : JetSections f U →+* ℝ where
  toFun s := scalar f s x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable def pureCoordinate {U : Opens X} (q : Y)
    (h : ∀ x : U, f x.val ∈ chartOpen (E := F) q) (l : F →L[ℝ] ℝ) : JetSections f U := by
  apply pureJet f (fun x => l.comp (chartEquiv (E := F) q (baseMap f h x)).toContinuousLinearMap)
  let e := trivializationAt F (TangentSpace (𝓘(ℝ,F))) q
  let K : tangentOver f U → TangentBundle (𝓘(ℝ,F)) Y := Pullback.lift (⇑f) ∘ Subtype.val
  have hK := (smooth_pullback_lift f).comp (contMDiff_subtype_val (U := tangentOver f U))
  have hs : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ((𝓘(ℝ,F)).prod (𝓘(ℝ,F))) ∞ (e ∘ K) := by
    rw [← contMDiffOn_univ]
    exact e.contMDiffOn.comp hK.contMDiffOn
      (fun p _ => e.mem_source.mpr (h (tangentBase f U p)))
  apply (l.contDiff.contMDiff.comp (contMDiff_snd.comp hs)).congr
  intro p
  rfl

private theorem pureCoordinate_fixed (G : GrothendieckConnection f)
    {U : Opens X} (q : Y) (h : ∀ x : U, f x.val ∈ chartOpen (E := F) q) (l : F →L[ℝ] ℝ) :
    G.transport U (pureCoordinate f q h l) = pureCoordinate f q h l := by
  let g : SmoothMap F F Y Y := ContMDiffMap.id
  let b := pureCoordinate g q (fun y : chartOpen (E := F) q => y.property) l
  have hz (y : chartOpen (E := F) q) (w : F) : scalarDerivative g b y w = 0 := by
    unfold scalarDerivative
    change mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,ℝ)) (fun _ : chartOpen (E := F) q => (0 : ℝ)) y w = 0
    rw [mfderiv_const]
    rfl
  refine jets_ext f (G.diagonal U _ ) ?_
  intro x v
  apply G.overBase U (chartOpen (E := F) q) h b (pureCoordinate f q h l) _ x v
  intro y
  refine ⟨rfl, fun w => ?_⟩
  change l (chartEquiv (E := F) q (baseMap f h y) w) =
    l (chartEquiv (E := F) q (baseMap f h y) w) - scalarDerivative g b (baseMap f h y) w
  exact (congrArg (fun r : ℝ => l (chartEquiv (E := F) q (baseMap f h y) (show F from w)) - r)
    (hz (baseMap f h y) (show F from w))).trans (sub_zero _) |>.symm

private theorem pure_fixed_on_chart [FiniteDimensional ℝ F] (G : GrothendieckConnection f)
    {U : Opens X} (q : Y) (h : ∀ x : U, f x.val ∈ chartOpen (E := F) q)
    (s : JetSections f U) (hs : ∀ x, scalar f s x = 0) :
    G.transport U s = s := by
  classical
  let e := trivializationAt F (TangentSpace (𝓘(ℝ,F))) q
  let t := e.pullback f
  letI : MemTrivializationAtlas t := ⟨⟨e, inferInstance, rfl⟩⟩
  let B := Module.finBasis ℝ F
  let N (i : Fin (Module.finrank ℝ F)) := pureCoordinate f q h (coordLinear i)
  let η (i : Fin (Module.finrank ℝ F)) (y : U) : tangentOver f U :=
    ⟨⟨y.val, t.symm y.val (B i)⟩, y.property⟩
  have ht (y : U) : y.val ∈ t.baseSet := h y
  have hη (i : Fin (Module.finrank ℝ F)) :
      ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ∞ (η i) := by
    apply (ContMDiff.subtypeVal_comp_iff (tangentOver f U) _).mp
    have hpair : ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ∞
        (fun y : U => (y.val, B i)) := contMDiff_subtype_val.prodMk contMDiff_const
    have h' : ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ∞
        (fun y : U => t.toPartialEquiv.symm (y.val, B i)) := by
      rw [← contMDiffOn_univ]
      exact t.contMDiffOn_symm.comp hpair.contMDiffOn (fun y _ => t.mem_target.mpr (ht y))
    exact h'.congr (fun y => t.mk_symm (ht y) (B i))
  let a (i : Fin (Module.finrank ℝ F)) : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ :=
    ⟨fun y => linear f s y (η i y).val.snd, s.property.2.comp (hη i)⟩
  have hB (i : Fin (Module.finrank ℝ F)) (y : U) :
      chartEquiv (E := F) q (baseMap f h y) (η i y).val.snd = B i := by
    change (t (⟨y.val, t.symm y.val (B i)⟩ : PullbackTangent f)).2 = _
    rw [t.mk_symm (ht y), t.apply_symm_apply (t.mem_target.mpr (ht y))]
  have heq : s = ∑ i, scalarRing f U (a i) * N i := by
    refine jets_ext f ?_ ?_
    · intro y
      change scalar f s y = scalarAt f y (∑ i, scalarRing f U (a i) * N i)
      have hsum : scalarAt f y (∑ i, scalarRing f U (a i) * N i) =
          ∑ i, scalarAt f y (scalarRing f U (a i) * N i) :=
        map_sum (scalarAt f y).toAddMonoidHom (fun i => scalarRing f U (a i) * N i) Finset.univ
      rw [hs y, hsum]
      apply (Finset.sum_eq_zero ?_).symm
      intro i _
      exact mul_zero (a i y)
    · intro y v
      change linear f s y v = linearAt f y v (∑ i, scalarRing f U (a i) * N i)
      have hlin := map_sum (linearAt (U := U) f y (show F from v))
        (fun i => scalarRing f U (a i) * N i) Finset.univ
      rw [hlin]
      change F at v
      let w (i : Fin (Module.finrank ℝ F)) : F := (η i y).val.snd
      let L : F →L[ℝ] F := (chartEquiv (E := F) q (baseMap f h y)).toContinuousLinearMap
      let c (i : Fin (Module.finrank ℝ F)) : ℝ := coordLinear i (L v)
      have hw (i : Fin (Module.finrank ℝ F)) : L (w i) = B i := hB i y
      have hrepr : v = ∑ i, c i • w i := by
        apply (chartEquiv (E := F) q (baseMap f h y)).injective
        change L v = L (∑ i, c i • w i)
        calc
          _ = ∑ i, c i • B i := (B.sum_repr (L v)).symm
          _ = ∑ i, L (c i • w i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul, hw]
          _ = _ := (map_sum L _ _).symm
      let P : F →L[ℝ] ℝ := linear f s y
      change P v = _
      calc
        _ = ∑ i, c i * P (w i) :=
          (congrArg P hrepr).trans ((map_sum P _ _).trans
            (Finset.sum_congr rfl fun i _ => P.map_smul (c i) (w i)))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          change _ = (((scalarRing f U (a i)).val y) * ((N i).val y)).snd v
          rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
          change _ = a i y * (coordLinear i (chartEquiv (E := F) q (baseMap f h y) v)) + 0 * 0
          rw [zero_mul, add_zero, mul_comm]
          rfl
  calc
    G.transport U s = G.transport U (∑ i, scalarRing f U (a i) * N i) :=
      congrArg (G.transport U) heq
    _ = ∑ i, G.transport U (scalarRing f U (a i) * N i) :=
      (G.transport U).map_sum (fun i => scalarRing f U (a i) * N i) Finset.univ
    _ = s := ?_
  rw [heq]
  apply Finset.sum_congr rfl
  intro i _
  rw [(G.transport U).map_mul]
  have hn := pureCoordinate_fixed f G q h (coordLinear i)
  change G.transport U (N i) = N i at hn
  rw [hn]
  refine jets_ext f ?_ ?_
  · intro y
    change scalar f (G.transport U (scalarRing f U (a i))) y * 0 = a i y * 0
    simp
  intro y v
  change ((G.transport U (scalarRing f U (a i))).val y * (N i).val y).snd v =
    ((scalarRing f U (a i)).val y * (N i).val y).snd v
  simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
  change scalar f (G.transport U (scalarRing f U (a i))) y * linear f (N i) y v + 0 * _ =
    scalar f (scalarRing f U (a i)) y * linear f (N i) y v + 0 * _
  rw [G.diagonal, zero_mul, zero_mul]

private theorem pure_fixed [FiniteDimensional ℝ F] (G : GrothendieckConnection f)
    {U : Opens X} (s : JetSections f U) (hs : ∀ x, scalar f s x = 0) :
    G.transport U s = s := by
  refine jets_ext f (G.diagonal U s) ?_
  intro x v
  let q := f x.val
  let V := chartOpen (E := F) q
  let W : Opens X := U ⊓ ⟨f ⁻¹' (V : Set Y), V.isOpen.preimage f.contMDiff.continuous⟩
  have hU : W ≤ U := inf_le_left
  have hV : ∀ y : W, f y.val ∈ V := fun y => y.property.2
  let y : W := ⟨x.val, x.property, center_mem_chart (E := F) q⟩
  have he := G.restriction W U hU s
  rw [pure_fixed_on_chart f G q hV (restrictJets f hU s)
    (fun z => hs (Opens.inclusion hU z))] at he
  exact congrArg (fun b : JetSections f W => linear f b y v) he

section Correspondence

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem groth_ext {G K : GrothendieckConnection f}
    (h : G.transport = K.transport) : G = K := by
  cases G
  cases K
  cases h
  rfl

private theorem to_from (G : GrothendieckConnection f) : toGroth f (fromGroth f G) = G := by
  have h : ∀ U, (toGroth f (fromGroth f G)).transport U = G.transport U := by
    intro U
    apply RingEquiv.ext
    intro s
    refine jets_ext f (fun x => (G.diagonal U s x).symm) ?_
    intro x v
    let a : C^∞⟮𝓘(ℝ,E), U; ℝ⟯ := ⟨scalar f s, s.property.1⟩
    let b := s - scalarRing f U a
    have hb : ∀ y, scalar f b y = 0 := fun y => sub_self (scalar f s y)
    have hs : s = scalarRing f U a + b := by dsimp [b]; abel
    have he : G.transport U s = G.transport U (scalarRing f U a) + b := by
      calc
        _ = G.transport U (scalarRing f U a + b) := congrArg (G.transport U) hs
        _ = _ := by rw [(G.transport U).map_add, pure_fixed f G b hb]
    have hd := delta_localLift f G a x x.val (center_mem_chart (E := E) x.val) v
    change linear f s x v + 1 * scalarDerivative f s x (recoverLift f G x.val v) =
      linear f (G.transport U s) x v
    rw [he]
    change linear f s x v + 1 * scalarDerivative f s x (recoverLift f G x.val v) =
      delta f G U x a v + (linear f s x v - 0)
    change delta f G U x a v = scalarDerivative f s x (recoverLift f G x.val v) at hd
    rw [hd]
    ring
  exact groth_ext f (funext h)

private theorem toGroth_injective : Function.Injective (toGroth f) := by
  intro H K hk
  have hh : H.lift = K.lift := by
    funext x
    ext v
    let U := chartOpen (E := E) x
    let y : U := ⟨x, center_mem_chart (E := E) x⟩
    apply chart_test_sep (E := E) x y
    intro a
    let b := scalarRing f U a
    have he := congrArg (fun G : GrothendieckConnection f => linear f (G.transport U b) y v) hk
    have hd (L : EhresmannConnection f) :
        linear f ((toGroth f L).transport U b) y v =
          mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) a y (L.lift x v) := by
      change (0 : ℝ) + 1 * dScalar f b y (L.lift x v) = _
      rw [zero_add, one_mul]
      rfl
    exact (hd H).symm.trans (he.trans (hd K))
  cases H
  cases K
  cases hh
  rfl

theorem correspondence :
    ∃ e : EhresmannConnection f ≃ GrothendieckConnection f,
      ∀ (H : EhresmannConnection f) (U : Opens X) (s : JetSections f U)
        (x : U) (v : TangentSpace (𝓘(ℝ,F)) (f x.val)),
        linear f ((e H).transport U s) x v =
          linear f s x v + scalarDerivative f s x (H.lift x.val v) := by
  refine ⟨Equiv.ofBijective (toGroth f) ⟨toGroth_injective f, fun G => ⟨fromGroth f G, to_from f G⟩⟩, ?_⟩
  intro H U s x v
  change linear f s x v + 1 * scalarDerivative f s x (H.lift x.val v) = _
  rw [one_mul]

end Correspondence

end OMA.JetProof

theorem OMA.solution : type_of% @OMA.S_mo_353836.main := by
  intro E F _ _ _ _ X Y _ _ _ _ _ _ _ _ _ _ _ _ g hg
  exact OMA.JetProof.correspondence ⟨g, hg.contMDiff⟩
