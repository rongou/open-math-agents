import OMAStatements.S_mo_446614
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/- Crux.
For every d n : ℕ, every G : Type* with Group, TopologicalSpace,
ChartedSpace (Fin d → ℝ), and LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ instances,
and every ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ, put
r(g)(i)(j) = (ρ g).val i j. Suppose r is smooth on G and an immersion
at 1, with source model 𝓘(ℝ, Fin d → ℝ) and target model
𝓘(ℝ, Fin n → Fin n → ℝ). For the frame e obtained by differentiating
left translation of the coordinate basis at 1, there exists
p : OpenPartialHomeomorph (Fin d → ℝ) G with 0 ∈ p.source and p 0 = 1.
There exist neighborhoods U of 0 and W of 1 such that for every v ∈ U,
p is smooth at v and GeodesicEndpoint e 1 v (p v), and for every q ∈ W,
p.symm is smooth at q.

In matrix and left-frame velocity coordinates the geodesic equation is
quadratic after subtracting the identity matrix. Its linear part has
square zero. The analytic solution of the resulting integral equation
agrees with the local geodesic by ODE uniqueness.
-/

open scoped BigOperators Bundle ContDiff Manifold Interval Topology Matrix.Norms.Elementwise
open Set Filter Function Bundle Manifold
open OMA.S_mo_446614


noncomputable section
namespace OMA.MO446614

local instance (n : ℕ) : ChartedSpace (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) :=
  chartedSpaceSelf _

section ODE
open ContinuousLinearMap

private abbrev Time := Set.Icc (-1 : ℝ) 2
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem timeBounds : (-1 : ℝ) ≤ 2 := by norm_num
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def clock (t : ℝ) : Time := Set.projIcc (-1) 2 timeBounds t
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem clock_mem {t : ℝ} (ht : t ∈ Time) : (clock t : ℝ) = t :=
  congrArg Subtype.val (Set.projIcc_of_mem timeBounds ht)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem continuous_clock : Continuous clock := continuous_projIcc (h := timeBounds)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def extend (u : C(Time, E)) : ℝ → E := fun t ↦ u (clock t)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem continuous_extend (u : C(Time, E)) : Continuous (extend u) :=
  u.continuous.comp continuous_clock

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def integrate (u : C(Time, E)) : C(Time, E) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), extend u s
  continuous_toFun :=
    ((intervalIntegral.differentiable_integral_of_continuous
      (continuous_extend u)).continuous).comp continuous_subtype_val

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem integrate_bound (u : C(Time, E)) : ‖integrate u‖ ≤ 2 * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖∫ s in (0 : ℝ)..(t : ℝ), extend u s‖ ≤ _
  have ht : |(t : ℝ) - 0| ≤ 2 := by
    rw [sub_zero, abs_le]
    have := t.property.1
    exact ⟨by linarith, t.property.2⟩
  calc
    _ ≤ ‖u‖ * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ ↦ u.norm_coe_le_norm (clock s))
    _ ≤ 2 * ‖u‖ := by rw [mul_comm 2]; gcongr

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def volterra : C(Time, E) →L[ℝ] C(Time, E) :=
  LinearMap.mkContinuous
    { toFun := integrate
      map_add' := by
        intro u v
        ext t
        change (∫ s in (0 : ℝ)..(t : ℝ), extend u s + extend v s) =
          (∫ s in (0 : ℝ)..(t : ℝ), extend u s) + (∫ s in (0 : ℝ)..(t : ℝ), extend v s)
        exact intervalIntegral.integral_add
          ((continuous_extend u).intervalIntegrable _ _) ((continuous_extend v).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext t
        change (∫ s in (0 : ℝ)..(t : ℝ), c • extend u s) =
          c • (∫ s in (0 : ℝ)..(t : ℝ), extend u s)
        exact intervalIntegral.integral_smul c _ }
    2 integrate_bound

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def pointwiseBilin (B : E →L[ℝ] E →L[ℝ] E) :
    C(Time, E) →L[ℝ] C(Time, E) →L[ℝ] C(Time, E) :=
  (LinearMap.mk₂ ℝ
    (fun u v ↦ (⟨fun t ↦ B (u t) (v t),
      by
        have hu : Continuous (fun t : Time ↦ u t) := u.continuous
        have hv : Continuous (fun t : Time ↦ v t) := v.continuous
        exact (B.continuous.comp hu).clm_apply hv⟩ : C(Time, E)))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)).mkContinuous₂ ‖B‖ (by
      intro u v
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      calc
        ‖B (u t) (v t)‖ ≤ ‖B‖ * ‖u t‖ * ‖v t‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
          gcongr
          · exact u.norm_coe_le_norm t
          · exact v.norm_coe_le_norm t)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def linearIntegral (A : E →L[ℝ] E) :
    C(Time, E) →L[ℝ] C(Time, E) :=
  volterra.comp (A.compLeftContinuous ℝ Time)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem linearIntegral_sq (A : E →L[ℝ] E) (hA : A.comp A = 0)
    (u : C(Time, E)) : linearIntegral A (linearIntegral A u) = 0 := by
  have hann (x : E) : A (A x) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] using
      DFunLike.congr_fun hA x
  ext t
  change (∫ s in (0 : ℝ)..(t : ℝ), A
    (∫ r in (0 : ℝ)..(clock s : ℝ), A (u (clock r)))) = 0
  have hin (s : ℝ) :
      IntervalIntegrable (fun r ↦ A (u (clock r))) MeasureTheory.volume 0 (clock s : ℝ) :=
    (A.continuous.comp (continuous_extend u)).intervalIntegrable _ _
  have hz (s : ℝ) : A (∫ r in (0 : ℝ)..(clock s : ℝ), A (u (clock r))) = 0 := by
    rw [← A.intervalIntegral_comp_comm (hin s)]
    simp only [hann, intervalIntegral.integral_zero]
  simp only [hz, intervalIntegral.integral_zero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def linearIntegralEquiv (A : E →L[ℝ] E) (hA : A.comp A = 0) :
    C(Time, E) ≃L[ℝ] C(Time, E) :=
  { (ContinuousLinearMap.id ℝ (C(Time, E)) - linearIntegral A).toLinearMap with
    invFun := ContinuousLinearMap.id ℝ (C(Time, E)) + linearIntegral A
    left_inv := by
      intro u
      change u - linearIntegral A u + linearIntegral A (u - linearIntegral A u) = u
      rw [map_sub, linearIntegral_sq A hA, sub_zero, sub_add_cancel]
    right_inv := by
      intro u
      change u + linearIntegral A u - linearIntegral A (u + linearIntegral A u) = u
      rw [map_add, linearIntegral_sq A hA, add_zero, add_sub_cancel_right]
    continuous_toFun := (ContinuousLinearMap.id ℝ (C(Time, E)) - linearIntegral A).continuous
    continuous_invFun := (ContinuousLinearMap.id ℝ (C(Time, E)) + linearIntegral A).continuous }

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def residual (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) :
    C(Time, E) → C(Time, E) :=
  fun u ↦ u - linearIntegral A u - volterra (pointwiseBilin B u u)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem residual_zero (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) :
    residual A B 0 = 0 := by
  have hB : pointwiseBilin B 0 = 0 := (pointwiseBilin B).map_zero
  simp only [residual, map_zero (linearIntegral A), hB, ContinuousLinearMap.zero_apply,
    map_zero (volterra (E := E)), sub_zero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem residual_smooth (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) :
    ContDiff ℝ ω (residual A B) := by
  exact (contDiff_id.sub (linearIntegral A).contDiff).sub
    (volterra.contDiff.comp
      (((pointwiseBilin B).contDiff.comp contDiff_id).clm_apply contDiff_id))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem residual_deriv (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (hA : A.comp A = 0) :
    HasFDerivAt (residual A B) (linearIntegralEquiv A hA : _ →L[ℝ] _) 0 := by
  have h := ((pointwiseBilin B).hasFDerivAt (x := (0 : C(Time, E)))).clm_apply
    (hasFDerivAt_id (0 : C(Time, E)))
  have h' : HasFDerivAt (fun u ↦ pointwiseBilin B u u)
      (0 : C(Time, E) →L[ℝ] C(Time, E)) 0 := by
    have hB : pointwiseBilin B 0 = 0 := (pointwiseBilin B).map_zero
    have hB' : (pointwiseBilin B).flip 0 = 0 := (pointwiseBilin B).flip.map_zero
    simpa only [id_eq, hB, hB', ContinuousLinearMap.zero_comp, zero_add] using h
  have hd := (((ContinuousLinearMap.id ℝ (C(Time, E)) - linearIntegral A).hasFDerivAt
    (x := 0)).sub ((volterra (E := E)).hasFDerivAt.comp 0 h'))
  rw [ContinuousLinearMap.comp_zero, sub_zero] at hd
  change HasFDerivAt
    (⇑(ContinuousLinearMap.id ℝ (C(Time, E)) - linearIntegral A) -
      (volterra (E := E)) ∘ fun u ↦ pointwiseBilin B u u)
    (ContinuousLinearMap.id ℝ (C(Time, E)) - linearIntegral A) 0
  exact hd

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem local_quadratic_flow (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (hA : A.comp A = 0) :
    ∃ F : E → C(Time, E), ContDiffAt ℝ ω F 0 ∧ F 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, extend (F x) 0 = x ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 2,
        HasDerivAt (extend (F x)) (A (extend (F x) t) +
          B (extend (F x) t) (extend (F x) t)) t) ∧
      ∀ t : Time, HasFDerivAt (fun x ↦ F x t)
        (ContinuousLinearMap.id ℝ E + (t : ℝ) • A) 0 := by
  let T := linearIntegralEquiv A hA
  let hinv : ContDiffAt ℝ ω (residual A B) 0 := (residual_smooth A B).contDiffAt
  have hd : HasFDerivAt (residual A B) (T : _ →L[ℝ] _) 0 := residual_deriv A B hA
  let K : E →L[ℝ] C(Time, E) := ContinuousLinearMap.const ℝ Time
  let P := hinv.toOpenPartialHomeomorph (residual A B) hd (by simp)
  let F : E → C(Time, E) := P.symm ∘ K
  have hsource : 0 ∈ P.source := hinv.mem_toOpenPartialHomeomorph_source hd (by simp)
  have htarget : 0 ∈ P.target := by
    have h := P.map_source hsource
    simpa [P, residual_zero] using h
  have hF0 : F 0 = 0 := by
    have h := P.left_inv hsource
    simpa [F, P, residual_zero] using h
  have hF : ContDiffAt ℝ ω F 0 := by
    apply ContDiffAt.comp _ _ K.contDiff.contDiffAt
    rw [map_zero]
    change ContDiffAt ℝ ω (hinv.localInverse hd (by simp)) 0
    simpa only [residual_zero] using hinv.to_localInverse hd (by simp)
  have hFd : HasFDerivAt F ((T.symm : _ →L[ℝ] _).comp K) 0 := by
    have h : HasFDerivAt P.symm (T.symm : _ →L[ℝ] _) 0 := by
      simpa only [P, ContDiffAt.toOpenPartialHomeomorph, HasStrictFDerivAt.localInverse_def,
        residual_zero] using (hinv.hasStrictFDerivAt' hd (by simp)).to_localInverse.hasFDerivAt
    rw [← K.map_zero] at h
    exact h.comp 0 K.hasFDerivAt
  refine ⟨F, hF, hF0, ?_, ?_⟩
  · have hev : ∀ᶠ x in 𝓝 0, K x ∈ P.target := by
      exact K.continuous.continuousAt.preimage_mem_nhds
        (P.open_target.mem_nhds (by simpa only [map_zero] using htarget))
    filter_upwards [hev] with x hx
    let u := F x
    let w := A.compLeftContinuous ℝ Time u + pointwiseBilin B u u
    have hres : residual A B u = K x := P.right_inv hx
    have hu : u = K x + volterra w := by
      simp only [residual, sub_sub, sub_eq_iff_eq_add] at hres
      simpa only [w, map_add, linearIntegral, ContinuousLinearMap.comp_apply] using hres
    have h_eq {t : ℝ} (ht : t ∈ Time) :
        extend u t = x + ∫ s in (0 : ℝ)..t, extend w s := by
      conv_lhs => rw [extend, hu]
      change x + (∫ s in (0 : ℝ)..(clock t : ℝ), extend w s) = _
      rw [clock_mem ht]
    refine ⟨by simpa using h_eq (show (0 : ℝ) ∈ Time by norm_num [Time]), fun t ht ↦ ?_⟩
    have hder := ((continuous_extend w).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x
    have heq : extend u =ᶠ[𝓝 t] (fun a ↦ x + ∫ s in (0 : ℝ)..a, extend w s) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Time, Icc_mem_nhds ht.1 ht.2, fun _ hs ↦ h_eq hs⟩
    have hw : extend w t = A (extend u t) + B (extend u t) (extend u t) := by
      rw [extend, show w (clock t) = A (u (clock t)) + B (u (clock t)) (u (clock t)) from rfl]
      rfl
    rw [← show extend w t = A (extend (F x) t) +
        B (extend (F x) t) (extend (F x) t) from hw]
    exact hder.congr_of_eventuallyEq heq
  · intro t
    have h := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp 0 hFd
    change HasFDerivAt (fun x ↦ F x t) _ 0 at h
    convert h using 1
    ext x
    change x + (t : ℝ) • A x = x + ∫ _ in (0 : ℝ)..(t : ℝ), A x
    rw [intervalIntegral.integral_const, sub_zero]


end ODE

section Comparison
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem uniform_ode_comparison {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [CompleteSpace D] (x₀ : D)
    (P : D → D) (Q : E → E) (j : D → E)
    (hP : ContDiffAt ℝ 1 P x₀) (hQ : ContDiffAt ℝ 1 Q 0)
    (hj : ContDiffAt ℝ 1 j x₀) (hj₀ : j x₀ = 0)
    (hjPQ : ∀ᶠ x in 𝓝 x₀, fderiv ℝ j x (P x) = Q (j x))
    (F : E → C(Time, E)) (hF : ContinuousAt F 0) (hF₀ : F 0 = 0)
    (hFode : ∀ᶠ y in 𝓝 0,
      extend (F y) 0 = y ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 2,
        HasDerivAt (extend (F y)) (Q (extend (F y) t)) t)
    (s : Set D) (hs : s ∈ 𝓝 x₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ α : D × ℝ → D,
      (∀ᶠ x in 𝓝 x₀, α (x, 0) = x ∧
        ∀ t ∈ Set.Ioo (-ε) ε, α (x, t) ∈ s ∧
          HasDerivAt (fun t' ↦ α (x, t')) (P (α (x, t))) t ∧
          j (α (x, t)) = extend (F (j x)) t) := by
  obtain ⟨η, hη, a, r, L, K, hr, hpic⟩ := IsPicardLindelof.of_contDiffAt_one hP
  obtain ⟨α, hα, hcont⟩ :=
    (hpic 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hα hcont
  have hxball : Metric.closedBall x₀ (r : ℝ) ∈ 𝓝 x₀ :=
    Metric.closedBall_mem_nhds _ (by exact_mod_cast hr)
  have htball : Icc (-η) η ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hη
  have hpball : Metric.closedBall x₀ (r : ℝ) ×ˢ Icc (-η) η ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds hxball htball
  have hα₀ : α (x₀, 0) = x₀ := (hα _ (mem_of_mem_nhds hxball)).1
  have hαc : ContinuousAt α (x₀, (0 : ℝ)) :=
    (hcont _ (mem_of_mem_nhds hpball)).continuousAt hpball
  obtain ⟨K', U, hU, hlip⟩ := hQ.exists_lipschitzOnWith
  have hjc := hj.continuousAt
  have hj_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ j x := by
    have hh : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 j x := hj.eventually (by simp)
    exact hh.mono fun _ hx ↦ hx.differentiableAt (by simp)
  have hfirst : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)),
      α z ∈ s ∧ DifferentiableAt ℝ j (α z) ∧
        fderiv ℝ j (α z) (P (α z)) = Q (j (α z)) ∧ j (α z) ∈ U := by
    have hh : ∀ᶠ x in 𝓝 x₀, j x ∈ U :=
      hjc.preimage_mem_nhds (hj₀ ▸ hU)
    have ha : Tendsto α (𝓝 (x₀, (0 : ℝ))) (𝓝 x₀) := by
      have ht := hαc.tendsto
      rw [hα₀] at ht
      exact ht
    exact ha.eventually ((show ∀ᶠ x in 𝓝 x₀, x ∈ s from hs).and (hj_diff.and (hjPQ.and hh)))
  have hsecondC : ContinuousAt (fun z : D × ℝ ↦ extend (F (j z.1)) z.2) (x₀, (0 : ℝ)) := by
    have hah : ContinuousAt (fun z : D × ℝ ↦ F (j z.1)) (x₀, (0 : ℝ)) :=
      hF.comp_of_eq (hjc.comp continuous_fst.continuousAt) hj₀
    have hclock : ContinuousAt (fun z : D × ℝ ↦ clock z.2) (x₀, (0 : ℝ)) :=
      continuous_clock.continuousAt.comp continuous_snd.continuousAt
    exact continuous_eval.continuousAt.comp (hah.prodMk hclock)
  have hsecond : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), extend (F (j z.1)) z.2 ∈ U := by
    apply hsecondC.preimage_mem_nhds
    simpa [hj₀, hF₀, extend] using hU
  have hFnear := hjc.tendsto.eventually (hj₀ ▸ hFode)
  have hBoth : ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ),
      (α z ∈ s ∧ DifferentiableAt ℝ j (α z) ∧
        fderiv ℝ j (α z) (P (α z)) = Q (j (α z)) ∧ j (α z) ∈ U) ∧
      extend (F (j z.1)) z.2 ∈ U := by
    rw [← nhds_prod_eq]
    exact hfirst.and hsecond
  obtain ⟨W, hW, T, hT, hWT⟩ := Filter.mem_prod_iff.1 hBoth
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
  let ε := min δ (min η 1)
  have hε : 0 < ε := lt_min hδ (lt_min hη zero_lt_one)
  have hεη : ε ≤ η := (min_le_right ..).trans (min_le_left ..)
  have hε1 : ε ≤ 1 := (min_le_right ..).trans (min_le_right ..)
  have hεT : Ioo (-ε) ε ⊆ T := by
    apply subset_trans _ hδT
    rw [Real.ball_eq_Ioo]
    intro t ht
    simp only [zero_sub, zero_add, mem_Ioo] at *
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ..)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left ..)⟩
  refine ⟨ε, hε, hε1, α, ?_⟩
  filter_upwards [hW, hxball, hFnear] with x hxW hxball hxF
  have ht0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hαder (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      HasDerivAt (fun t' ↦ α (x, t')) (P (α (x, t))) t := by
    have ha : -η < t := lt_of_le_of_lt (neg_le_neg hεη) ht.1
    have hb : t < η := lt_of_lt_of_le ht.2 hεη
    exact ((hα x hxball).2 t ⟨ha.le, hb.le⟩).hasDerivAt (Icc_mem_nhds ha hb)
  have hαeq : EqOn (fun t ↦ j (α (x, t))) (extend (F (j x))) (Ioo (-ε) ε) := by
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ Q) (s := fun _ ↦ U)
      (fun _ _ ↦ hlip) ht0
    · intro t ht
      have hh := (hWT (show (x, t) ∈ W ×ˢ T from ⟨hxW, hεT ht⟩)).1
      refine ⟨?_, hh.2.2.2⟩
      rw [← hh.2.2.1]
      exact hh.2.1.hasFDerivAt.comp_hasDerivAt t (hαder t ht)
    · intro t ht
      refine ⟨hxF.2 t ?_, (hWT (show (x, t) ∈ W ×ˢ T from ⟨hxW, hεT ht⟩)).2⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [(hα x hxball).1, hxF.1]
  exact ⟨(hα x hxball).1, fun t ht ↦
    ⟨(hWT (show (x, t) ∈ W ×ˢ T from ⟨hxW, hεT ht⟩)).1.1, hαder t ht, hαeq ht⟩⟩


end Comparison

section Frame

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace (Fin d → ℝ) G] [LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ G]


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def leftDeriv (g p : G) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ g * q) p

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem left_derivative_comp (g h p : G) :
    (leftDeriv (d := d) g (h * p)).comp (leftDeriv (d := d) h p) = leftDeriv (d := d) (g * h) p := by
  have hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ g * q) (h * p) :=
    (contMDiffAt_mul_left (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ h * q) p :=
    (contMDiffAt_mul_left (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).mdifferentiableAt (by simp)
  have heq : (fun q : G ↦ g * q) ∘ (fun q : G ↦ h * q) = fun q ↦ (g * h) * q :=
    funext fun q ↦ (mul_assoc g h q).symm
  let D : (G → G) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := fun f ↦ mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f p
  have hc : (leftDeriv (d := d) g (h * p)).comp (leftDeriv (d := d) h p) =
      D ((fun q : G ↦ g * q) ∘ (fun q : G ↦ h * q)) := (mfderiv_comp p hg hh).symm
  exact hc.trans (congrArg D heq)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftDeriv_one (p : G) :
    leftDeriv 1 p = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  unfold leftDeriv
  have hi : (fun q : G ↦ 1 * q) = id := by ext q; simp
  rw [hi, mfderiv_id]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def leftFrameAt (g : G) : (Fin d → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℝ) g :=
  LinearEquiv.ofLinear (leftDeriv g 1).toLinearMap (leftDeriv g⁻¹ g).toLinearMap
    (by
      apply LinearMap.ext
      intro v
      change leftDeriv g 1 (leftDeriv g⁻¹ g v) = v
      have h := congrArg (fun f : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ f v) (left_derivative_comp (d := d) g g⁻¹ g)
      rw [inv_mul_cancel, mul_inv_cancel, leftDeriv_one] at h
      exact h)
    (by
      apply LinearMap.ext
      intro v
      change leftDeriv g⁻¹ g (leftDeriv g 1 v) = v
      have h := congrArg (fun f : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ f v) (left_derivative_comp (d := d) g⁻¹ g (1 : G))
      simpa only [mul_one, inv_mul_cancel, leftDeriv_one, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using h)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrameAt_one (v : (Fin d → ℝ)) : leftFrameAt (1 : G) v = v := by
  change leftDeriv (1 : G) 1 v = v
  rw [leftDeriv_one]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrameAt_mul (g h : G) (v : (Fin d → ℝ)) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ g * q) h (leftFrameAt h v) = leftFrameAt (g * h) v := by
  change leftDeriv g h (leftDeriv h 1 v) = leftDeriv (g * h) 1 v
  simpa only [mul_one, ContinuousLinearMap.comp_apply] using
    congrArg (fun f : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ f v) (left_derivative_comp (d := d) g h (1 : G))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_smooth (v : (Fin d → ℝ)) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓘(ℝ, Fin d → ℝ)).tangent ∞
      (fun g : G ↦ (⟨g, leftFrameAt g v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℝ) G)) := by
  let fg : G → TangentBundle 𝓘(ℝ, Fin d → ℝ) G := fun g ↦ TotalSpace.mk' (Fin d → ℝ) g 0
  let fv : G → TangentBundle 𝓘(ℝ, Fin d → ℝ) G := fun _ ↦ TotalSpace.mk' (Fin d → ℝ) 1 v
  let F₁ : G → TangentBundle 𝓘(ℝ, Fin d → ℝ) G × TangentBundle 𝓘(ℝ, Fin d → ℝ) G := fun g ↦ (fg g, fv g)
  have S₁ : ContMDiff 𝓘(ℝ, Fin d → ℝ) ((𝓘(ℝ, Fin d → ℝ)).tangent.prod (𝓘(ℝ, Fin d → ℝ)).tangent) ∞ F₁ :=
    (contMDiff_zeroSection _ _).prodMk contMDiff_const
  let F₂ := (equivTangentBundleProd 𝓘(ℝ, Fin d → ℝ) G 𝓘(ℝ, Fin d → ℝ) G).symm
  have S₂ : ContMDiff ((𝓘(ℝ, Fin d → ℝ)).tangent.prod (𝓘(ℝ, Fin d → ℝ)).tangent) ((𝓘(ℝ, Fin d → ℝ)).prod 𝓘(ℝ, Fin d → ℝ)).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ := tangentMap ((𝓘(ℝ, Fin d → ℝ)).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin d → ℝ) (fun p : G × G ↦ p.1 * p.2)
  have S₃ : ContMDiff ((𝓘(ℝ, Fin d → ℝ)).prod 𝓘(ℝ, Fin d → ℝ)).tangent (𝓘(ℝ, Fin d → ℝ)).tangent ∞ F₃ :=
    (contMDiff_mul 𝓘(ℝ, Fin d → ℝ) ∞).contMDiff_tangentMap (by simp)
  have hfun : ((F₃ ∘ F₂) ∘ F₁) =
      fun g : G ↦ (⟨g, leftFrameAt g v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℝ) G) := by
    funext g
    let f : G × G → G := fun p ↦ p.1 * p.2
    let a : (Fin d → ℝ) := (mfderiv ((𝓘(ℝ, Fin d → ℝ)).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin d → ℝ) f (g, 1)) (0, v)
    have hmd : MDifferentiableAt ((𝓘(ℝ, Fin d → ℝ)).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin d → ℝ) f (g, 1) :=
      (contMDiff_mul 𝓘(ℝ, Fin d → ℝ) ∞).mdifferentiableAt (by simp)
    have ha : a = leftDeriv g 1 v := by
      have hh := mfderiv_prod_eq_add_apply (v := (show TangentSpace ((𝓘(ℝ, Fin d → ℝ)).prod 𝓘(ℝ, Fin d → ℝ)) (g, (1 : G))
        from (0, v))) hmd
      let D : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ q * 1) g
      change a = D 0 + leftDeriv g 1 v at hh
      rw [D.map_zero, zero_add] at hh
      exact hh
    exact congrArg₂ (fun (p : G) (w : (Fin d → ℝ)) ↦ (⟨p, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℝ) G))
      (mul_one g) ha
  rw [← hfun]
  exact (S₃.comp S₂).comp S₁

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def leftFrame : OrthonormalFrame d G :=
  ⟨leftFrameAt, fun i ↦ leftFrame_smooth (Pi.single i 1)⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_bracket (p : G) (i j k : Fin d) :
    bracketCoeff (leftFrame : OrthonormalFrame d G) p i j k =
      bracketCoeff (leftFrame : OrthonormalFrame d G) 1 i j k := by
  have hv (l : Fin d) : frameVector (leftFrame : OrthonormalFrame d G) l =
      mulInvariantVectorField (I := 𝓘(ℝ, Fin d → ℝ)) (G := G) (Pi.single l 1) := rfl
  let bracket := VectorField.mlieBracket 𝓘(ℝ, Fin d → ℝ)
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin d → ℝ)) (G := G) (Pi.single i 1))
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin d → ℝ)) (G := G) (Pi.single j 1))
  letI : LieGroup 𝓘(ℝ, Fin d → ℝ) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
  have hB : mulInvariantVectorField (I := 𝓘(ℝ, Fin d → ℝ)) (bracket 1) = bracket :=
    mulInvariantVector_mlieBracket (I := 𝓘(ℝ, Fin d → ℝ)) _ _
  simp only [bracketCoeff, hv]
  change ((leftFrameAt p).symm (bracket p)) k =
    ((leftFrameAt (1 : G)).symm (bracket 1)) k
  have hval (q : G) : bracket q = leftFrameAt q (bracket 1) := (congrFun hB q).symm
  let b : (Fin d → ℝ) := bracket 1
  have he (q : G) : ((leftFrameAt q).symm (bracket q)) k = b k :=
    (congrArg (fun v : TangentSpace 𝓘(ℝ, Fin d → ℝ) q ↦ ((leftFrameAt q).symm v) k) (hval q)).trans
      (congrArg (fun v : (Fin d → ℝ) ↦ v k) ((leftFrameAt q).symm_apply_apply b))
  exact (he p).trans (he 1).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_connection (p : G) (i j k : Fin d) :
    connectionCoeff (leftFrame : OrthonormalFrame d G) p i j k =
      connectionCoeff (leftFrame : OrthonormalFrame d G) 1 i j k := by
  simp only [connectionCoeff, leftFrame_bracket p]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem frameDeriv_const (e : OrthonormalFrame d G) (i : Fin d) (c : ℝ) (p : G) :
    frameDeriv e i (fun _ ↦ c) p = 0 := by
  unfold frameDeriv
  rw [mfderiv_const]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_curvature (p : G) (a : Fin 4 → Fin d) :
    curvatureCoeff (leftFrame : OrthonormalFrame d G) p a =
      curvatureCoeff (leftFrame : OrthonormalFrame d G) 1 a := by
  have hc (i j k : Fin d) :
      (fun q : G ↦ connectionCoeff (leftFrame : OrthonormalFrame d G) q i j k) =
      fun _ ↦ connectionCoeff (leftFrame : OrthonormalFrame d G) 1 i j k :=
    funext fun q ↦ leftFrame_connection q i j k
  simp only [curvatureCoeff, hc, frameDeriv_const, leftFrame_connection p, leftFrame_bracket p]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_curvatureDerivative (k : ℕ) (p : G) (a : Fin (k + 4) → Fin d) :
    curvatureDerivative (leftFrame : OrthonormalFrame d G) k p a =
      curvatureDerivative (leftFrame : OrthonormalFrame d G) k 1 a := by
  induction k generalizing p with
  | zero => exact leftFrame_curvature p a
  | succ k ih =>
    have hc (b : Fin (k + 4) → Fin d) :
        (fun q : G ↦ curvatureDerivative (leftFrame : OrthonormalFrame d G) k q b) =
        fun _ ↦ curvatureDerivative (leftFrame : OrthonormalFrame d G) k 1 b :=
      funext fun q ↦ ih q b
    simp only [curvatureDerivative, hc, frameDeriv_const, leftFrame_connection p, ih p]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_curvatureBound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : G,
      ∑ a, (curvatureDerivative (leftFrame : OrthonormalFrame d G) k p a) ^ 2 ≤ C ^ 2 := by
  let s := ∑ a, (curvatureDerivative (leftFrame : OrthonormalFrame d G) k 1 a) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨Real.sqrt s, Real.sqrt_nonneg _, fun p ↦ ?_⟩
  simp only [leftFrame_curvatureDerivative k p, Real.sq_sqrt hs]
  exact le_rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_translate_endpoint (g p q : G) (v : (Fin d → ℝ))
    (h : GeodesicEndpoint (leftFrame : OrthonormalFrame d G) p v q) :
    GeodesicEndpoint (leftFrame : OrthonormalFrame d G) (g * p) v (g * q) := by
  obtain ⟨a, b, c, u, ha, hb, h0, hu, h1, hcu⟩ := h
  refine ⟨a, b, fun t ↦ g * c t, u, ha, hb, congrArg (g * ·) h0, hu, congrArg (g * ·) h1, ?_⟩
  intro t ht
  obtain ⟨hpos, hvel⟩ := hcu t ht
  constructor
  · have hmul : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun y : G ↦ g * y) (c t) :=
      (contMDiffAt_mul_left (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).mdifferentiableAt (by simp)
    have hd := hmul.hasMFDerivAt.comp t hpos
    have hD : (leftDeriv g (c t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (leftFrameAt (c t) (u t))) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (leftFrameAt (g * c t) (u t)) := by
      apply ContinuousLinearMap.ext
      intro z
      change leftDeriv g (c t) (z • leftFrameAt (c t) (u t)) =
        z • leftFrameAt (g * c t) (u t)
      let a : (Fin d → ℝ) := leftFrameAt (c t) (u t)
      let b : (Fin d → ℝ) := leftFrameAt (g * c t) (u t)
      change leftDeriv g (c t) (z • a) = z • b
      exact ((leftDeriv (d := d) g (c t)).map_smul z a).trans
        (congrArg (fun x : (Fin d → ℝ) ↦ z • x) (leftFrameAt_mul g (c t) (u t)))
    change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℝ) (fun t ↦ g * c t) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (leftFrameAt (g * c t) (u t)))
    rw [← hD]
    exact hd
  · simpa only [leftFrame_connection (g * c t), leftFrame_connection (c t)] using hvel

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem sq_ball_subset_ball (r : ℝ) (hr : 0 < r) :
    {v : (Fin d → ℝ) | ∑ i, (v i) ^ 2 < r ^ 2} ⊆ Metric.ball 0 r := by
  intro v hv
  change (∑ i, (v i) ^ 2) < r ^ 2 at hv
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
  intro i
  have hi := Finset.single_le_sum
    (f := fun i : Fin d ↦ (v i) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  by_contra! h
  nlinarith [sq_abs (v i), mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg (v i)) hr.le)]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem leftFrame_uniform_of_identity (f : OpenPartialHomeomorph (Fin d → ℝ) G)
    (h0 : 0 ∈ f.source) (hf0 : f 0 = 1)
    (hfa : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f v)
    (hga : ∀ᶠ p in 𝓝 (1 : G), ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f.symm p)
    (he : ∀ᶠ v in 𝓝 0, GeodesicEndpoint (leftFrame : OrthonormalFrame d G) 1 v (f v)) :
    HasBoundedGeometry (leftFrame : OrthonormalFrame d G) := by
  refine ⟨?_, leftFrame_curvatureBound⟩
  have hf := hfa.self_of_nhds
  have hgf : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f.symm (f v) :=
    hf.continuousAt.tendsto.eventually (hf0.symm ▸ hga)
  have hall := (show ∀ᶠ v in 𝓝 0, v ∈ f.source from f.open_source.mem_nhds h0).and
    (hfa.and (hgf.and he))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hall
  let U : Set (Fin d → ℝ) := {v | ∑ i, (v i) ^ 2 < r ^ 2}
  have hopen : IsOpen U := isOpen_lt
    (continuous_finset_sum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
  have hU {v : (Fin d → ℝ)} (hv : v ∈ U) :
      v ∈ f.source ∧ ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f v ∧
        ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f.symm (f v) ∧
        GeodesicEndpoint (leftFrame : OrthonormalFrame d G) 1 v (f v) :=
    hball (sq_ball_subset_ball r hr hv)
  let f₀ := f.restrOpen U hopen
  have hsource : f₀.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact fun v hv ↦ (hU hv).1
  have hsm : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f₀ f₀.source := by
    intro v hv
    exact (hU (hsource ▸ hv)).2.1.contMDiffWithinAt
  have hsmi : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f₀.symm f₀.target := by
    intro q hq
    have hsmq := (hU (hsource ▸ f₀.map_target hq)).2.2.1
    change ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f₀.symm (f₀ (f₀.symm q)) at hsmq
    rw [f₀.right_inv hq] at hsmq
    exact hsmq.contMDiffWithinAt
  refine ⟨r, hr, fun p ↦ ?_⟩
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Fin d → ℝ) ∞
  let L := Homeomorph.mulLeft p
  let fp := f₀.transHomeomorph L
  refine ⟨fp, hsource, ?_, ?_, ?_⟩
  · change ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ ((fun q ↦ p * q) ∘ f₀) f₀.source
    exact (contMDiff_mul_left (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).comp_contMDiffOn hsm
  · change ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (f₀.symm ∘ fun q ↦ p⁻¹ * q) fp.target
    exact hsmi.comp (contMDiff_mul_left (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).contMDiffOn
      (fun q hq ↦ hq)
  · intro v hv
    have he₀ := (hU (hsource ▸ hv)).2.2.2
    change GeodesicEndpoint (leftFrame : OrthonormalFrame d G) p v (p * f v)
    simpa only [mul_one] using leftFrame_translate_endpoint p 1 (f v) v he₀


end Frame

section Inverse

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem smooth_local_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f : V → V} {x : V} {L : V ≃L[ℝ] V}
    (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) (hd : HasFDerivAt f (L : V →L[ℝ] V) x) :
    ∃ p : OpenPartialHomeomorph V V, (p : V → V) = f ∧ x ∈ p.source ∧
      (∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ p.symm y) := by
  let p := hf.self_of_nhds.toOpenPartialHomeomorph f hd (by simp)
  have hx : x ∈ p.source := hf.self_of_nhds.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨p, rfl, hx, ?_⟩
  have hy : f x ∈ p.target := p.map_source hx
  have hunits : ∀ᶠ z in 𝓝 x, IsUnit (fderiv ℝ f z) := by
    apply (hf.self_of_nhds.continuousAt_fderiv (by simp)).tendsto.eventually
    apply Units.isOpen.mem_nhds
    rw [show fderiv ℝ f x = (L : V →L[ℝ] V) from hd.fderiv]
    exact L.toUnit.isUnit
  have hpre : Tendsto p.symm (𝓝 (f x)) (𝓝 x) := by
    have h := (p.continuousAt_symm hy).tendsto
    rw [show p.symm (f x) = x from p.left_inv hx] at h
    exact h
  filter_upwards [p.open_target.mem_nhds hy, hpre.eventually hf, hpre.eventually hunits]
    with y hyt hys hyu
  obtain ⟨v, hv⟩ := hyu
  apply p.contDiffAt_symm (f₀' := ContinuousLinearEquiv.ofUnit v) hyt _ hys
  change HasFDerivAt f (v : V →L[ℝ] V) (p.symm y)
  rw [hv]
  exact (hys.differentiableAt (by simp)).hasFDerivAt

section Chart
variable {d : ℕ} {G : Type*} [TopologicalSpace G] [ChartedSpace (Fin d → ℝ) G]
  [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ G]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_left_derivative {C : OpenPartialHomeomorph G (Fin d → ℝ)}
    (hm : C ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ G) {g : G} (hg : g ∈ C.source) :
    (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C.symm (C g)).comp (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C g) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  have h := ((contMDiffAt_symm_of_mem_maximalAtlas hm (C.map_source hg)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp g
      ((contMDiffAt_of_mem_maximalAtlas hm hg).mdifferentiableAt (by simp)).hasMFDerivAt
  have h' := h.congr_of_eventuallyEq
    (show (id : G → G) =ᶠ[𝓝 g] C.symm ∘ C from
      (show ∀ᶠ w in 𝓝 g, w ∈ C.source from C.open_source.mem_nhds hg).mono (fun w hw ↦ (C.left_inv hw).symm))
  have hh := h'.mfderiv
  rw [mfderiv_id] at hh
  exact hh.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_right_derivative {C : OpenPartialHomeomorph G (Fin d → ℝ)}
    (hm : C ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ G) {x : (Fin d → ℝ)} (hx : x ∈ C.target) :
    (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C (C.symm x)).comp (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C.symm x) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  have h := ((contMDiffAt_of_mem_maximalAtlas hm (C.map_target hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x
      ((contMDiffAt_symm_of_mem_maximalAtlas hm hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have h' := h.congr_of_eventuallyEq
    (show (id : (Fin d → ℝ) → (Fin d → ℝ)) =ᶠ[𝓝 x] C ∘ C.symm from
      (show ∀ᶠ w in 𝓝 x, w ∈ C.target from C.open_target.mem_nhds hx).mono (fun w hw ↦ (C.right_inv hw).symm))
  have hh := h'.mfderiv
  rw [mfderiv_id] at hh
  exact hh.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_continuousLinearEquiv {C : OpenPartialHomeomorph G (Fin d → ℝ)}
    (hm : C ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ G) {g : G} (hg : g ∈ C.source) :
    ∃ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C g := by
  have hr := chart_right_derivative hm (C.map_source hg)
  rw [C.left_inv hg] at hr
  exact ⟨ContinuousLinearEquiv.equivOfInverse' _ _ hr (chart_left_derivative hm hg), rfl⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem smooth_local_inverse_chart {C : OpenPartialHomeomorph G (Fin d → ℝ)}
    (hm : C ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ G) {g : G} (hg : g ∈ C.source)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf₀ : f 0 = C g) (hf : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ f v)
    (hd : HasFDerivAt f (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C g) 0) :
    ∃ p : OpenPartialHomeomorph (Fin d → ℝ) G, (p : (Fin d → ℝ) → G) = C.symm ∘ f ∧
      0 ∈ p.source ∧ p 0 = g ∧
      (∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ p v) ∧
      (∀ᶠ q in 𝓝 g, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ p.symm q) := by
  obtain ⟨L, hL⟩ := chart_continuousLinearEquiv hm hg
  obtain ⟨p, hp, hp₀, hpi⟩ := smooth_local_inverse hf (hL.symm ▸ hd)
  let q := p.trans C.symm
  have hpC : p 0 = C g := hp ▸ hf₀
  have hx : f 0 ∈ C.target := hf₀.symm ▸ C.map_source hg
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · change C.symm ∘ p = C.symm ∘ f
    rw [hp]
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hp₀, ?_⟩
    change p 0 ∈ C.target
    rw [hpC]
    exact C.map_source hg
  · change C.symm (p 0) = g
    rw [hpC, C.left_inv hg]
  · have ht := hf.self_of_nhds.continuousAt.tendsto.eventually (C.open_target.mem_nhds hx)
    filter_upwards [hf, ht] with v hv hvt
    change ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (C.symm ∘ p) v
    rw [hp]
    exact (contMDiffAt_symm_of_mem_maximalAtlas hm hvt).comp v hv.contMDiffAt
  · have hct : Tendsto C (𝓝 g) (𝓝 (f 0)) := hf₀.symm ▸ (C.continuousAt hg).tendsto
    filter_upwards [C.open_source.mem_nhds hg, hct.eventually hpi] with y hy hyt
    change ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (p.symm ∘ C) y
    exact hyt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hm hy)

end Chart

end Inverse

section MatrixDefinitions
open ContinuousLinearMap

local instance (n : ℕ) : ChartedSpace (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) :=
  chartedSpaceSelf _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def asBilinear {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : D →ₗ[ℝ] E →ₗ[ℝ] F) : D →L[ℝ] E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

section Matrix

variable {d n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace (Fin d → ℝ) G] [LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ G]


-- Use the coordinate function space for calculus and the matrix algebra for multiplication.
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def matrixIdentity (n : ℕ) : Fin n → Fin n → ℝ := (1 : Matrix (Fin n) (Fin n) ℝ)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def matrixMultiply (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
  let M : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    asBilinear (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ))
  M

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem matrixMultiply_one (n : ℕ) (a : Fin n → Fin n → ℝ) :
    matrixMultiply n (matrixIdentity n) a = a :=
  Matrix.one_mul (M := a)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def matrixRep (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) : G → (Fin n → Fin n → ℝ) :=
  fun g ↦ (ρ g).val

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem matrixRep_one (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) :
    matrixRep ρ 1 = matrixIdentity n := by
  exact congrArg Units.val (map_one ρ)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem matrixRep_mul (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (g h : G) :
    matrixRep ρ (g * h) = matrixMultiply n (matrixRep ρ g) (matrixRep ρ h) := by
  exact congrArg Units.val (map_mul ρ g h)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def matrixTangent (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
  mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) 1

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem matrixRep_differential (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hρ : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ)) (p : G) (v : (Fin d → ℝ)) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) p (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ p * q) 1 v) =
      matrixMultiply n (matrixRep ρ p) (matrixTangent ρ v) := by
  have hs (q : G) : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) q :=
    hρ.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ p * q) 1 :=
    (contMDiffAt_mul_left (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).mdifferentiableAt (by simp)
  have hcomp : matrixRep ρ ∘ (fun q ↦ p * q) = matrixMultiply n (matrixRep ρ p) ∘ matrixRep ρ :=
    funext (matrixRep_mul ρ p)
  have hleft := mfderiv_comp_apply (1 : G) (hs (p * 1)) hl v
  have hright := mfderiv_comp_apply (1 : G)
    ((matrixMultiply n (matrixRep ρ p)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      (x := matrixRep ρ 1)) (hs 1) v
  erw [hcomp] at hleft
  erw [hleft] at hright
  have hder : mfderiv 𝓘(ℝ, Fin n → Fin n → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixMultiply n (matrixRep ρ p)) (matrixRep ρ 1) =
      matrixMultiply n (matrixRep ρ p) :=
    (matrixMultiply n (matrixRep ρ p)).hasFDerivAt.hasMFDerivAt.mfderiv
  erw [hder] at hright
  have hp : p * 1 = p := mul_one p
  change (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) (p * 1) : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ))
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (fun q : G ↦ p * q) 1 v) =
        matrixMultiply n (matrixRep ρ p) (matrixTangent ρ v) at hright
  rw [hp] at hright
  exact hright

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def velocityQuadratic (c : Fin d → Fin d → Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  asBilinear (LinearMap.mk₂ ℝ
    (fun u v l ↦ -(∑ i, ∑ j, u i * v j * c i j l))
    (by
      intro u v w
      ext l
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add])
    (by
      intro a u v
      ext l
      simp only [Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (by
      intro u v w
      ext l
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, neg_add])
    (by
      intro a u v
      ext l
      simp only [Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def matrixLinear (L : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ)) : (Fin n → Fin n → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) × (Fin d → ℝ) :=
  (L.comp (ContinuousLinearMap.snd ℝ (Fin n → Fin n → ℝ) (Fin d → ℝ))).prod 0

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem matrixLinear_sq (L : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ)) :
    (matrixLinear L).comp (matrixLinear L) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  change (L (0 : (Fin d → ℝ)), (0 : (Fin d → ℝ))) = (0, 0)
  rw [L.map_zero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def matrixBilinear (L : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ))
    (c : Fin d → Fin d → Fin d → ℝ) : (Fin n → Fin n → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) × (Fin d → ℝ) :=
  asBilinear (LinearMap.mk₂ ℝ
    (fun z w ↦ (matrixMultiply n z.1 (L w.2), velocityQuadratic c z.2 w.2))
    (by intros; simp [map_add])
    (by intros; simp [map_smul])
    (by intros; simp [map_add])
    (by intros; simp [map_smul]))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem matrixODE_eval (L : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ))
    (c : Fin d → Fin d → Fin d → ℝ) (z : (Fin n → Fin n → ℝ) × (Fin d → ℝ)) :
    matrixLinear L z + matrixBilinear L c z z =
      (matrixMultiply n (z.1 + matrixIdentity n) (L z.2), velocityQuadratic c z.2 z.2) := by
  change (L z.2 + matrixMultiply n z.1 (L z.2), 0 + velocityQuadratic c z.2 z.2) = _
  simp [map_add, matrixMultiply_one, add_comm]

section Coordinates

variable (f : G → (Fin n → Fin n → ℝ))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def localRetract (f' : G → (Fin n → Fin n → ℝ)) (h' : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ f' (1 : G)) :
    (Fin n → Fin n → ℝ) → (Fin d → ℝ) := fun z ↦ ((h'.equiv.symm (h'.codChart z)) : (Fin d → ℝ) × h'.complement).1

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem localRetract_comp (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ f (1 : G)) (g : G) (hg : g ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).source) :
    localRetract (d := d) f h (f g) = (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) g := by
  have hw := (IsImmersionAt.writtenInCharts (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) (show (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).extend 𝓘(ℝ, Fin d → ℝ) g ∈ ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).extend 𝓘(ℝ, Fin d → ℝ)).target from
    ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).extend 𝓘(ℝ, Fin d → ℝ)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using hg))
  change (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) (f ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).symm ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) g))) = (IsImmersionAt.equiv (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) g, 0) at hw
  rw [(IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).left_inv hg] at hw
  simp [localRetract, hw]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem localRetract_smooth (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ f (1 : G)) :
    ContDiffOn ℝ ∞ (localRetract (d := d) f h) (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).source := by
  have hc : ContDiffOn ℝ ∞ (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h) (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).source :=
    (contMDiffOn_of_mem_maximalAtlas (IsImmersionAt.codChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h)).contDiffOn
  exact ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (IsImmersionAt.complement (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h)).contDiff.comp (IsImmersionAt.equiv (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := f) h).symm.contDiff).comp_contDiffOn hc

end Coordinates
end Matrix

end MatrixDefinitions

section MatrixFlow

variable {d n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace (Fin d → ℝ) G] [LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ G]


variable (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def frameConnection : Fin d → Fin d → Fin d → ℝ :=
  connectionCoeff (leftFrame : OrthonormalFrame d G) 1

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def chartMatrix (ρ' : G →* Matrix.GeneralLinearGroup (Fin n) ℝ)
    (h' : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ') (1 : G)) (x : (Fin d → ℝ)) : (Fin n → Fin n → ℝ) :=
  matrixRep ρ' (h'.domChart.symm x)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def chartMatrixState (ρ' : G →* Matrix.GeneralLinearGroup (Fin n) ℝ)
    (h' : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ') (1 : G)) (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin n → Fin n → ℝ) × (Fin d → ℝ) :=
  (chartMatrix (d := d) ρ' h' z.1 - matrixIdentity n, z.2)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private def chartField (ρ' : G →* Matrix.GeneralLinearGroup (Fin n) ℝ)
    (h' : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ') (1 : G)) (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  ((fderiv ℝ (localRetract (d := d) (matrixRep ρ') h') (chartMatrix (d := d) ρ' h' z.1))
      (matrixMultiply n (chartMatrix (d := d) ρ' h' z.1) (matrixTangent ρ' z.2)),
    velocityQuadratic (frameConnection (d := d) (G := G)) z.2 z.2)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chartMatrix_smooth (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G)) (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    {x : (Fin d → ℝ)} (hx : x ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).target) : ContDiffAt ℝ ∞ (chartMatrix (d := d) ρ h) x :=
  (hf.contMDiffAt.comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (IsImmersionAt.domChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) hx)).contDiffAt

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chartField_smooth (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G)) (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    {x : (Fin d → ℝ)} (hx : x ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).target) : ContDiffAt ℝ 1 (chartField (d := d) ρ h) (x, (0 : (Fin d → ℝ))) := by
  have hX : ContDiffAt ℝ ∞ (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ chartMatrix (d := d) ρ h z.1) (x, (0 : (Fin d → ℝ))) :=
    show ContDiffAt ℝ ∞ (chartMatrix (d := d) ρ h ∘ Prod.fst) (x, (0 : (Fin d → ℝ))) from
      (chartMatrix_smooth (d := d) ρ h hf hx).comp _ contDiffAt_fst
  have hR : ContDiffAt ℝ ∞ (localRetract (d := d) (matrixRep ρ) h) (chartMatrix (d := d) ρ h x) :=
    (localRetract_smooth (d := d) (matrixRep ρ) h).contDiffAt ((IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).open_source.mem_nhds
      ((IsImmersionAt.source_subset_preimage_source (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).map_target hx)))
  have hX₁ := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  have hD : ContDiffAt ℝ 1
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ fderiv ℝ (localRetract (d := d) (matrixRep ρ) h) (chartMatrix (d := d) ρ h z.1))
      (x, (0 : (Fin d → ℝ))) :=
    (hR.fderiv_right (m := 1) (by decide)).comp (x, (0 : (Fin d → ℝ))) hX₁
  have hY : ContDiffAt ℝ 1 (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ matrixTangent ρ z.2) (x, (0 : (Fin d → ℝ))) :=
    (matrixTangent ρ).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hM : ContDiffAt ℝ 1 (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ matrixMultiply n (chartMatrix (d := d) ρ h z.1) (matrixTangent ρ z.2))
      (x, (0 : (Fin d → ℝ))) :=
    ((matrixMultiply n).contDiff.contDiffAt.comp (x, (0 : (Fin d → ℝ))) hX₁).clm_apply hY
  have hW : ContDiffAt ℝ 1
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ velocityQuadratic (frameConnection (d := d) (G := G)) z.2 z.2)
      (x, (0 : (Fin d → ℝ))) :=
    ((velocityQuadratic (frameConnection (d := d) (G := G))).contDiff.contDiffAt.comp
      (x, (0 : (Fin d → ℝ))) contDiffAt_snd).clm_apply contDiffAt_snd
  exact (hD.clm_apply hM).prodMk hW

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem localRetract_derivative (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G)) (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    {g : G} (hg : g ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).source) :
    (fderiv ℝ (localRetract (d := d) (matrixRep ρ) h) (matrixRep ρ g)).comp
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) g) = mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) g := by
  have hr := ((localRetract_smooth (d := d) (matrixRep ρ) h).contDiffAt
    ((IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).open_source.mem_nhds ((IsImmersionAt.source_subset_preimage_source (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) hg))).differentiableAt
      (by simp)
  have hp := (hf.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt (x := g)
  have hd := hr.hasFDerivAt.hasMFDerivAt.comp g hp
  exact (hd.congr_of_eventuallyEq
    (show ⇑(IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) =ᶠ[𝓝 g] localRetract (d := d) (matrixRep ρ) h ∘ matrixRep ρ from
      (show ∀ᶠ w in 𝓝 g, w ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).source from (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).open_source.mem_nhds hg).mono
        (fun w hw ↦ (localRetract_comp (d := d) (matrixRep ρ) h w hw).symm))).mfderiv.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chartField_first (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G)) (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    (z : (Fin d → ℝ) × (Fin d → ℝ)) (hz : z.1 ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).target) :
    (chartField (d := d) ρ h z).1 =
      mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) (leftFrameAt ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2) := by
  have he := matrixRep_differential ρ hf ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2
  change mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1)
      (leftFrameAt ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2) = matrixMultiply n (chartMatrix (d := d) ρ h z.1) (matrixTangent ρ z.2) at he
  change fderiv ℝ (localRetract (d := d) (matrixRep ρ) h) (chartMatrix (d := d) ρ h z.1)
    (matrixMultiply n (chartMatrix (d := d) ρ h z.1) (matrixTangent ρ z.2)) = _
  rw [← he]
  exact congrArg (fun f : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ f (leftFrameAt ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2))
    (localRetract_derivative (d := d) ρ h hf ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).map_target hz))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chartField_lift (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G)) (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    (z : (Fin d → ℝ) × (Fin d → ℝ)) (hz : z.1 ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).target) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1 (chartField (d := d) ρ h z).1 =
      leftFrameAt ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2 := by
  rw [chartField_first (d := d) ρ h hf z hz]
  have hl := chart_left_derivative (IsImmersionAt.domChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).map_target hz)
  rw [(IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).right_inv hz] at hl
  exact congrArg (fun f : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ f (leftFrameAt ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2)) hl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chartMatrixState_intertwines (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G)) (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    (z : (Fin d → ℝ) × (Fin d → ℝ)) (hz : z.1 ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).target) :
    fderiv ℝ (chartMatrixState (d := d) ρ h) z (chartField (d := d) ρ h z) =
      matrixLinear (matrixTangent ρ) (chartMatrixState (d := d) ρ h z) +
        matrixBilinear (matrixTangent ρ) (frameConnection (d := d) (G := G))
          (chartMatrixState (d := d) ρ h z) (chartMatrixState (d := d) ρ h z) := by
  have hf' : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) :=
    hf.mdifferentiableAt (by simp)
  have hc' := (contMDiffAt_symm_of_mem_maximalAtlas (IsImmersionAt.domChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) hz).mdifferentiableAt
    (by simp)
  have hM := (hf'.hasMFDerivAt.comp z.1 hc'.hasMFDerivAt).hasFDerivAt
  have hfst := (hM.comp z (hasFDerivAt_fst (p := z))).sub_const (matrixIdentity n)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hd := hfst.differentiableAt.fderiv_prodMk hsnd.differentiableAt
  erw [hfst.fderiv, hsnd.fderiv] at hd
  erw [hd, matrixODE_eval]
  change (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) (matrixRep ρ) ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1)
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1 (chartField (d := d) ρ h z).1),
      velocityQuadratic (frameConnection (d := d) (G := G)) z.2 z.2) =
    (matrixMultiply n (chartMatrix (d := d) ρ h z.1 - matrixIdentity n + matrixIdentity n)
      (matrixTangent ρ z.2),
      velocityQuadratic (frameConnection (d := d) (G := G)) z.2 z.2)
  rw [sub_add_cancel, chartField_lift (d := d) ρ h hf z hz]
  congr 1
  exact matrixRep_differential ρ hf ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm z.1) z.2


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem rescaled_chart_geodesic (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G))
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ))
    (τ : ℝ) (hτ : 0 < τ) (α : ℝ → (Fin d → ℝ) × (Fin d → ℝ)) (v : (Fin d → ℝ)) (q : G)
    (hα₀ : α 0 = ((IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) (1 : G), τ⁻¹ • v))
    (hα₁ : (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm (α τ).1 = q)
    (hα : ∀ t ∈ Set.Ioo (-(2 * τ)) (2 * τ), (α t).1 ∈ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).target ∧
      HasDerivAt α (chartField (d := d) ρ h (α t)) t) :
    GeodesicEndpoint (leftFrame : OrthonormalFrame d G) 1 v q := by
  let c : ℝ → G := fun t ↦ (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm (α (τ * t)).1
  let u : ℝ → (Fin d → ℝ) := fun t ↦ τ • (α (τ * t)).2
  have h0 : c 0 = 1 := by
    simp only [c, mul_zero, hα₀, (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).left_inv (IsImmersionAt.mem_domChart_source (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h)]
  have hu : u 0 = v := by
    simp only [u, mul_zero, hα₀]
    exact smul_inv_smul₀ hτ.ne' v
  have h1 : c 1 = q := by simpa only [c, mul_one] using hα₁
  refine ⟨-1, 3 / 2, c, u, by norm_num, by norm_num, h0, hu, h1, ?_⟩
  intro t ht
  have htime : τ * t ∈ Set.Ioo (-(2 * τ)) (2 * τ) := by
    constructor
    · have hh := mul_lt_mul_of_pos_left ht.1 hτ
      linarith
    · have hh := mul_lt_mul_of_pos_left ht.2 hτ
      linarith
  obtain ⟨hchart, hder⟩ := hα _ htime
  have htder : HasDerivAt (τ * ·) τ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul τ
  have hαder := (hder.scomp t htder).hasFDerivAt
  constructor
  · have hpos := hαder.fst.hasMFDerivAt
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas (IsImmersionAt.domChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h)
      hchart).mdifferentiableAt (by simp)
    have hC := hs.hasMFDerivAt.comp t hpos
    have heq : (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm (α (τ * t)).1).comp
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (τ • chartField (d := d) ρ h (α (τ * t))))) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (leftFrameAt (c t) (u t)) := by
      apply ContinuousLinearMap.ext
      intro a
      change mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).symm (α (τ * t)).1
          (a • τ • (chartField (d := d) ρ h (α (τ * t))).1) =
        a • leftFrameAt (c t) (τ • (α (τ * t)).2)
      erw [map_smul, map_smul, chartField_lift (d := d) ρ h hf _ hchart, map_smul]
    change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℝ) c t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (leftFrameAt (c t) (u t)))
    rw [← heq]
    exact hC
  · have hv : HasDerivAt (fun t' ↦ (α t').2) (chartField (d := d) ρ h (α (τ * t))).2 (τ * t) := by
      refine hder.hasFDerivAt.snd.hasDerivAt.congr_deriv ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
      rfl
    let W := velocityQuadratic (frameConnection (d := d) (G := G))
    let w := (α (τ * t)).2
    have hu' : HasDerivAt u (τ • τ • W w w) t := (hv.scomp t htder).const_smul τ
    have heq : τ • τ • W w w = W (u t) (u t) := by
      change τ • τ • W w w = W (τ • w) (τ • w)
      rw [map_smul W, smul_apply, map_smul (W w)]
    rw [heq] at hu'
    change HasDerivAt u (fun l ↦ -∑ i, ∑ j, u t i * u t j *
      connectionCoeff (leftFrame : OrthonormalFrame d G) (c t) i j l) t
    simp only [leftFrame_connection (c t)]
    exact hu'

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem identity_exponential (h : IsImmersionAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ) (1 : G))
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (matrixRep ρ)) :
    ∃ p : OpenPartialHomeomorph (Fin d → ℝ) G, 0 ∈ p.source ∧ p 0 = 1 ∧
      (∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ p v) ∧
      (∀ᶠ q in 𝓝 (1 : G), ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ p.symm q) ∧
      (∀ᶠ v in 𝓝 0, GeodesicEndpoint (leftFrame : OrthonormalFrame d G) 1 v (p v)) := by
  let C := (IsImmersionAt.domChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h)
  let x₀ := C (1 : G)
  have hC₀ : (1 : G) ∈ C.source := (IsImmersionAt.mem_domChart_source (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h)
  have hx₀ : x₀ ∈ C.target := C.map_source hC₀
  have hC₀' : C.symm x₀ = (1 : G) := C.left_inv hC₀
  let z₀ : (Fin d → ℝ) × (Fin d → ℝ) := (x₀, 0)
  let A := matrixLinear (d := d) (matrixTangent (d := d) ρ)
  let B := matrixBilinear (d := d) (matrixTangent (d := d) ρ) (frameConnection (d := d) (G := G))
  let Q : (Fin n → Fin n → ℝ) × (Fin d → ℝ) → (Fin n → Fin n → ℝ) × (Fin d → ℝ) := fun z ↦ A z + B z z
  let J := chartMatrixState (d := d) ρ h
  let P := chartField (d := d) ρ h
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := C.target ×ˢ univ
  have hS : S ∈ 𝓝 z₀ := (C.open_target.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩
  have hJ₀' (v : (Fin d → ℝ)) : J (x₀, v) = (0, v) := by
    change (matrixRep ρ (C.symm x₀) - matrixIdentity n, v) = (0, v)
    rw [hC₀', matrixRep_one, sub_self]
  have hJ₀ : J z₀ = 0 := hJ₀' 0
  have hJ : ContDiffAt ℝ 1 J z₀ := by
    have hm := (chartMatrix_smooth (d := d) ρ h hf hx₀).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
    exact ((hm.comp z₀ contDiffAt_fst).sub contDiffAt_const).prodMk contDiffAt_snd
  have hQ : ContDiffAt ℝ 1 Q 0 :=
    A.contDiff.contDiffAt.add (B.contDiff.contDiffAt.clm_apply contDiffAt_id)
  have hJPQ : ∀ᶠ z in 𝓝 z₀, fderiv ℝ J z (P z) = Q (J z) := by
    filter_upwards [hS] with z hz
    exact chartMatrixState_intertwines (d := d) ρ h hf z hz.1
  -- Compare the analytic matrix flow with the solution in the immersion chart.
  obtain ⟨F, hF, hF₀, hFode, hFder⟩ := local_quadratic_flow A B (matrixLinear_sq _)
  obtain ⟨ε, hε, hε₁, α, hα⟩ := uniform_ode_comparison z₀ P Q J
    (chartField_smooth (d := d) ρ h hf hx₀) hQ hJ hJ₀ hJPQ F hF.continuousAt hF₀ hFode S hS
  let τ : ℝ := ε / 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₂ : 2 * τ = ε := by dsimp [τ]; ring
  have hτI : τ ∈ Set.Ioo (-ε) ε := by dsimp [τ]; constructor <;> linarith
  have hτT : τ ∈ Time := by constructor <;> linarith [hτI.2]
  let tτ : Time := clock τ
  have htτ : (tτ : ℝ) = τ := clock_mem hτT
  -- Evaluating at τ with initial velocity v / τ gives the time-one endpoint.
  let I₀ : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) × (Fin d → ℝ) := (0 : (Fin d → ℝ) →L[ℝ] (Fin n → Fin n → ℝ)).prod
    (τ⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ))
  let H : (Fin d → ℝ) → (Fin n → Fin n → ℝ) := fun v ↦ (F (I₀ v) tτ).1 + matrixIdentity n
  let R := localRetract (d := d) (matrixRep ρ) h
  let f : (Fin d → ℝ) → (Fin d → ℝ) := R ∘ H
  have hH₀ : H 0 = matrixIdentity n := by simp [H, I₀.map_zero, hF₀]
  have hR₀ : R (matrixIdentity n) = x₀ := by
    rw [← matrixRep_one ρ]
    exact localRetract_comp (d := d) (matrixRep ρ) h 1 hC₀
  have hf₀ : f 0 = x₀ := by change R (H 0) = x₀; rw [hH₀, hR₀]
  have hH : ContDiffAt ℝ ω H 0 := by
    have hFI : ContDiffAt ℝ ω (F ∘ I₀) 0 :=
      ContDiffAt.comp 0 (I₀.map_zero.symm ▸ hF) I₀.contDiff.contDiffAt
    have hEval := (ContinuousMap.evalCLM ℝ tτ).contDiff.contDiffAt.comp 0 hFI
    exact hEval.fst.add contDiffAt_const
  have hRmem : (matrixIdentity n) ∈ (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).source := by
    rw [← matrixRep_one ρ]
    exact (IsImmersionAt.mem_codChart_source (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h)
  have hfnear : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ f v := by
    have hdom : ∀ᶠ v in 𝓝 0, H v ∈ (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).source :=
      hH.continuousAt.preimage_mem_nhds (hH₀.symm ▸ (IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).open_source.mem_nhds hRmem)
    filter_upwards [hH.eventually (by simp), hdom] with v hv hdomv
    exact ((localRetract_smooth (d := d) (matrixRep ρ) h).contDiffAt
      ((IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).open_source.mem_nhds hdomv)).comp v (hv.of_le le_top)
  have hHder : HasFDerivAt H (matrixTangent ρ) 0 := by
    have hD : HasFDerivAt (fun x ↦ F x tτ) (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) × (Fin d → ℝ)) + (tτ : ℝ) • A) (I₀ 0) :=
      I₀.map_zero.symm ▸ hFder tτ
    have hF0der := hD.comp 0 I₀.hasFDerivAt
    have hH' := hF0der.fst.add_const (matrixIdentity n)
    refine hH'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change (0 : (Fin n → Fin n → ℝ)) + (tτ : ℝ) • matrixTangent ρ (τ⁻¹ • v) = matrixTangent ρ v
    rw [zero_add, htτ, map_smul, smul_inv_smul₀ hτ.ne']
  have hfd : HasFDerivAt f (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) C (1 : G)) 0 := by
    have hRder := ((localRetract_smooth (d := d) (matrixRep ρ) h).contDiffAt
      ((IsImmersionAt.codChart (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h).open_source.mem_nhds hRmem)).differentiableAt (by simp)
    have hD : HasFDerivAt R (fderiv ℝ R (matrixIdentity n)) (H 0) :=
      hH₀.symm ▸ hRder.hasFDerivAt
    have hd := hD.comp 0 hHder
    refine hd.congr_fderiv ?_
    change (fderiv ℝ R (matrixIdentity n)).comp (matrixTangent ρ) = _
    rw [← matrixRep_one ρ]
    exact localRetract_derivative (d := d) ρ h hf hC₀
  obtain ⟨p, hp, hp₀, hp₁, hps, hpis⟩ :=
    smooth_local_inverse_chart (IsImmersionAt.domChart_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℝ)) (J := 𝓘(ℝ, Fin n → Fin n → ℝ)) (f := matrixRep ρ) h) hC₀ hf₀ hfnear hfd
  refine ⟨p, hp₀, hp₁, hps, hpis, ?_⟩
  have hV : Tendsto (fun v : (Fin d → ℝ) ↦ (x₀, τ⁻¹ • v)) (𝓝 0) (𝓝 z₀) := by
    have ht : Continuous (fun v : (Fin d → ℝ) ↦ (x₀, τ⁻¹ • v)) :=
      continuous_const.prodMk (continuous_id.const_smul τ⁻¹)
    simpa only [smul_zero, z₀] using (ht.continuousAt (x := (0 : (Fin d → ℝ)))).tendsto
  filter_upwards [hV.eventually hα] with v hv
  let z : (Fin d → ℝ) × (Fin d → ℝ) := (x₀, τ⁻¹ • v)
  have hz₁ := hv.2 τ hτI
  have hzmem : (α (z, τ)).1 ∈ C.target := hz₁.1.1
  have hx : chartMatrix (d := d) ρ h (α (z, τ)).1 = H v := by
    have hEq := congrArg Prod.fst hz₁.2.2
    change chartMatrix (d := d) ρ h (α (z, τ)).1 - matrixIdentity n = (F (J z) tτ).1 at hEq
    rw [show J z = (0, τ⁻¹ • v) from hJ₀' _] at hEq
    exact sub_eq_iff_eq_add.mp hEq
  have hEnd : C.symm (α (z, τ)).1 = p v := by
    have hre := localRetract_comp (d := d) (matrixRep ρ) h (C.symm (α (z, τ)).1) (C.map_target hzmem)
    change R (chartMatrix (d := d) ρ h (α (z, τ)).1) = C (C.symm (α (z, τ)).1) at hre
    rw [hx, C.right_inv hzmem] at hre
    rw [hp]
    change C.symm (α (z, τ)).1 = C.symm (R (H v))
    rw [hre]
  apply rescaled_chart_geodesic (d := d) ρ h hf τ hτ (fun t ↦ α (z, t)) v (p v) hv.1 hEnd
  intro t ht
  have htb : t ∈ Set.Ioo (-ε) ε := by simpa only [hτ₂] using ht
  exact ⟨(hv.2 t htb).1.1, (hv.2 t htb).2.1⟩

end MatrixFlow

end OMA.MO446614

open OMA.MO446614 in
theorem OMA.solution : type_of% @OMA.S_mo_446614.main := by
  intro d n G _ _ _ _ ρ hρ
  have hr : IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (matrixRep ρ) := hρ
  have hs := hr.isImmersion.contMDiff
  obtain ⟨p, hp, hp₀, hps, hpis, he⟩ :=
    identity_exponential (d := d) ρ (hr.isImmersion.isImmersionAt 1) hs
  exact ⟨leftFrame, leftFrame_uniform_of_identity p hp hp₀ hps hpis he⟩
