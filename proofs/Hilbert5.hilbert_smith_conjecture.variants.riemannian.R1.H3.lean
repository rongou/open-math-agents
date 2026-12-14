import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1

-- Step Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.H3 of reduction Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.
-- The body below is the ACCEPTED root proof proofs/Hilbert5.hilbert_smith_conjecture.variants.riemannian.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported FormalConjectures.HilbertProblems.«5», which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_Hilbert5_hilbert_smith_conjecture_variants_riemannian).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).
/- Riemannian Hilbert–Smith. Geometry adapted from @mattdorman, action argument from @physbuzz and @tkaiman, analytic recognition from Maths and adbrw/HS_proof. Sources and licenses in CREDITS.md. -/
section
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
private def pointwiseM {n : ℕ} (p : E [×n]→L[ℝ] F) :
    MultilinearMap ℝ (fun _ : Fin n => C(T,E)) C(T,F) where
  toFun v := ⟨fun t => p (fun i => v i t),
    p.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i x y := by
    ext t
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_add v i x y
  map_update_smul' v i c x := by
    ext t
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_smul v i c x
private theorem pointwise_bound {n : ℕ} (p : E [×n]→L[ℝ] F) (v : Fin n → C(T,E)) :
    ‖pointwiseM p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm t))
    (norm_nonneg _))
private def pointwiseP (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(T,E) C(T,F) := fun n =>
  (pointwiseM (T := T) (p n)).mkContinuous ‖p n‖ (pointwise_bound (T := T) (p n))
set_option maxHeartbeats 1500000 in
theorem exists_analytic_superposition [CompleteSpace F] {f : E → F} (ha : AnalyticAt ℝ f 0) :
    ∃ S : C(T,E) → C(T,F), AnalyticAt ℝ S 0 ∧
      ∀ᶠ u in 𝓝 (0 : C(T,E)), ∀ t, S u t = f (u t) := by
  obtain ⟨p,r,hp⟩ := ha
  let q : FormalMultilinearSeries ℝ C(T,E) C(T,F) := pointwiseP p
  have hr : r ≤ q.radius := hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le
    (fun n => (pointwiseM (T := T) (p n)).mkContinuous_norm_le (norm_nonneg _) (pointwise_bound _)))
  refine ⟨q.sum, ⟨q, q.radius, q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)⟩, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : C(T,E)) hp.r_pos] with u hu t
  have ht : u t ∈ Metric.eball (0 : E) r := by
    simp only [Metric.mem_eball, edist_zero_right] at hu ⊢
    exact (enorm_le_iff_norm_le.mpr (u.norm_coe_le_norm t)).trans_lt hu
  have H := (ContinuousMap.evalCLM ℝ t : C(T,F) →L[ℝ] F).hasSum
    (q.hasSum (Metric.eball_subset_eball hr hu))
  change HasSum (fun n => (p n) (fun _ => u t)) (q.sum u t) at H
  exact H.unique (by simpa only [zero_add] using hp.hasSum ht)
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
open scoped ContDiff
variable {T E : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem analytic_path_fixed_point {f : E → E} (h0 : f 0 = 0)
    (ha : AnalyticAt ℝ f 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    (J : C(T,E) →L[ℝ] C(T,E)) :
    ∃ R : C(T,E) → C(T,E), AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧
      (∀ᶠ b in 𝓝 0, ∃ d : C(T,E), (∀ t, d t = f (R b t)) ∧ R b = b + J d) ∧
      (∀ᶠ u in 𝓝 0, ∀ d : C(T,E), (∀ t, d t = f (u t)) → R (u - J d) = u) := by
  obtain ⟨S,hS,hp⟩ := exists_analytic_superposition (T := T) ha
  have s0 : S 0 = 0 := by ext t; simpa [h0] using hp.self_of_nhds t
  have ds := hS.differentiableAt.hasFDerivAt
  have ds0 : fderiv ℝ S 0 = 0 := by
    ext u t
    let e : C(T,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
    have h₁ := e.hasFDerivAt.comp (0 : C(T,E)) ds
    have h₂ : HasFDerivAt (f ∘ e) (0 : C(T,E) →L[ℝ] E) 0 := by
      simpa using hd.comp (0 : C(T,E)) e.hasFDerivAt
    have eq : e ∘ S =ᶠ[𝓝 0] f ∘ e := hp.mono fun v hv => hv t
    have h := (h₁.congr_of_eventuallyEq eq.symm).unique h₂
    exact congrArg (fun L : C(T,E) →L[ℝ] E => L u) h
  rw [ds0] at ds
  let F : C(T,E) → C(T,E) := fun u => u - J (S u)
  let D := ContinuousLinearEquiv.refl ℝ C(T,E)
  have F0 : F 0 = 0 := by simp [F, s0]
  have a : ContDiffAt ℝ ω F 0 := contDiffAt_id.sub (J.contDiff.contDiffAt.comp _ hS.contDiffAt)
  have d : HasFDerivAt F (D : C(T,E) →L[ℝ] C(T,E)) 0 := by
    apply ((hasFDerivAt_id (𝕜 := ℝ) (0 : C(T,E))).sub (J.hasFDerivAt.comp _ ds)).congr_fderiv
    ext u t
    simp [D]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let I := a.toOpenPartialHomeomorph F d hn
  let R : C(T,E) → C(T,E) := I.symm
  have m : (0 : C(T,E)) ∈ I.source := a.mem_toOpenPartialHomeomorph_source d hn
  have R0 : R 0 = 0 := (congrArg R F0.symm).trans (I.left_inv m)
  have ar : ContDiffAt ℝ ω R 0 := F0 ▸ a.to_localInverse d hn
  have right : ∀ᶠ b in 𝓝 0, F (R b) = b := F0 ▸ I.eventually_right_inverse' m
  have left : ∀ᶠ u in 𝓝 0, R (F u) = u := I.eventually_left_inverse m
  refine ⟨R, ar.analyticAt, R0, ?_, ?_⟩
  · have tr : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [R0] using ar.continuousAt.tendsto
    filter_upwards [right, tr.eventually hp] with b hb h
    exact ⟨S (R b), h, (sub_eq_iff_eq_add).mp hb⟩
  · filter_upwards [left, hp] with u hu h
    intro d hd
    have eq : d = S u := ContinuousMap.ext fun t => (hd t).trans (h t).symm
    simpa only [eq] using hu
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set MeasureTheory
abbrev Time := Set.Icc (0 : ℝ) 1
def clip (t : ℝ) : Time := Set.projIcc 0 1 zero_le_one t
theorem continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)
@[simp] theorem clip_coe (t : Time) : clip (t : ℝ) = t := by simp [clip]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def volterra : C(Time,E) →L[ℝ] C(Time,E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => ∫ s in 0..(t:ℝ), u (clip s),
        (continuous_iff_continuousAt.mpr fun t =>
          ((u.continuous.comp continuous_clip).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt).comp
          continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext t
        exact intervalIntegral.integral_add
          ((u.continuous.comp continuous_clip).intervalIntegrable _ _)
          ((v.continuous.comp continuous_clip).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (by
      intro u
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
        (f := fun s => u (clip s)) (C := ‖u‖) (fun s _ => u.norm_coe_le_norm _)
      exact h.trans (by simpa [abs_of_nonneg t.property.1] using
        (mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg u))))
theorem volterra_apply (u : C(Time,E)) (t : Time) :
    volterra u t = ∫ s in 0..(t:ℝ), u (clip s) := rfl
def ramp : E →L[ℝ] C(Time,E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => (t:ℝ) • x, continuous_subtype_val.smul continuous_const⟩
      map_add' := by intro x y; ext t; exact smul_add _ _ _
      map_smul' := by intro a x; ext t; exact smul_comm _ _ _ }
    1 (by
      intro x
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      change ‖(t : ℝ) • x‖ ≤ 1 * ‖x‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))
@[simp] theorem ramp_apply (x : E) (t : Time) : ramp x t = (t:ℝ) • x := rfl
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
open scoped ContDiff
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
private theorem volterra_eq_of_derivative (u d : C(Time,E)) (x y : E)
    (hx : u (clip 0) = x)
    (h : ∀ t : Time, HasDerivWithinAt (fun s => u (clip s)) (d t + y)
      (Icc 0 1) (t:ℝ)) :
    u - volterra d = (ContinuousLinearMap.const ℝ Time) x + ramp y := by
  ext t
  let g (s : ℝ) := u (clip s) - s • y
  have cg : Continuous g := (u.continuous.comp continuous_clip).sub
    (continuous_id.smul continuous_const)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (t:ℝ)) : HasDerivAt g (d (clip s)) s := by
    have hsin : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans_le t.property.2⟩
    have he : (clip s : ℝ) = s := by simp [clip, Set.coe_projIcc, max_eq_right hsin.1.le, min_eq_right hsin.2.le]
    have h' := h (clip s)
    rw [he] at h'
    have dh := h'.hasDerivAt (Icc_mem_nhds hsin.1 hsin.2)
    simpa [g] using! dh.sub ((hasDerivAt_id' s).smul_const y)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 cg.continuousOn hd
    ((d.continuous.comp continuous_clip).intervalIntegrable _ _)
  change u t - (∫ s in 0..(t:ℝ), d (clip s)) = x + (t:ℝ) • y
  rw [H]
  simp [g,hx]
  abel
theorem analytic_paths_of_flat_ode {f : E → E} (ha : AnalyticAt ℝ f 0)
    (h0 : f 0 = 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    {a b : P → E} (aa : AnalyticAt ℝ a 0) (ab : AnalyticAt ℝ b 0)
    (a0 : a 0 = 0) (b0 : b 0 = 0) {U : P → C(Time,E)} (u0 : U 0 = 0)
    (hc : ContinuousAt U 0) (hi : ∀ᶠ p in 𝓝 0, U p (clip 0) = a p)
    (hode : ∀ᶠ p in 𝓝 0, ∀ t : Time,
      HasDerivWithinAt (fun s => U p (clip s)) (f (U p t) + b p) (Icc 0 1) (t:ℝ)) :
    AnalyticAt ℝ U 0 := by
  obtain ⟨R,hr,_,_,hun⟩ := analytic_path_fixed_point h0 ha hd (volterra (E := E))
  obtain ⟨S,_,hs⟩ := exists_analytic_superposition (T := Time) ha
  let B (p : P) := (ContinuousLinearMap.const ℝ Time) (a p) + ramp (b p)
  have B0 : B 0 = 0 := by simp [B,a0,b0]
  have hB : AnalyticAt ℝ B 0 := (((ContinuousLinearMap.const ℝ Time).analyticAt _).comp aa).add
    ((ramp.analyticAt _).comp ab)
  have hR : AnalyticAt ℝ R (B 0) := B0.symm ▸ hr
  apply (hR.comp hB).congr
  have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa only [u0] using hc.tendsto
  filter_upwards [ht.eventually hun, ht.eventually hs, hi, hode] with p huni hS hi' h'O
  have hv := volterra_eq_of_derivative (U p) (S (U p)) (a p) (b p) hi'
    (fun t => by simpa [hS t] using h'O t)
  exact (congrArg R hv.symm).trans (huni (S (U p)) hS)
variable [CompleteSpace P]
theorem analytic_time_one_logarithmic_ode {A : E → P →L[ℝ] E}
    (hA : AnalyticAt ℝ A 0) {u : E × P → C(Time,E)}
    (h0 : u 0 = 0) (hc : ContinuousAt u 0)
    (hi : ∀ᶠ z in 𝓝 0, u z (clip 0) = z.1)
    (hode : ∀ᶠ z in 𝓝 0, ∀ t : Time, HasDerivWithinAt (fun s => u z (clip s))
      (A (u z t) z.2) (Icc 0 1) (t:ℝ)) :
    AnalyticAt ℝ (fun z => u z (clip 1)) 0 := by
  let X := E × P
  let l := ContinuousLinearMap.inl ℝ E P
  let r := ContinuousLinearMap.inr ℝ E P
  let a := ContinuousLinearMap.fst ℝ E P
  let b := ContinuousLinearMap.snd ℝ E P
  let F (z : X) := l ((A z.1 - A 0) z.2)
  let L : X →L[ℝ] X := l ∘L A 0 ∘L b
  have f0 : F 0 = 0 := by simp [F]
  have dA : ContDiffAt ℝ ω (fun z : X => A z.1 - A 0) 0 :=
    (hA.contDiffAt.comp (0:X) contDiffAt_fst).sub contDiffAt_const
  have af : AnalyticAt ℝ F 0 := (l.contDiff.contDiffAt.comp _ (dA.clm_apply contDiffAt_snd)).analyticAt
  have df : HasFDerivAt F (0 : X →L[ℝ] X) 0 := by
    apply (l.hasFDerivAt.comp (0:X)
      ((dA.differentiableAt (by simp)).hasFDerivAt.clm_apply b.hasFDerivAt)).congr_fderiv
    ext z <;> simp [b]
  let U (z : X) : C(Time,X) :=
    l.compLeftContinuous ℝ Time (u z) + (ContinuousLinearMap.const ℝ Time) (r z.2)
  have hU (z : X) (t : Time) : U z t = (u z t, z.2) := by simp [U,l,r]
  have U0 : U 0 = 0 := by ext t <;> simp [hU,h0]
  have cU : ContinuousAt U 0 :=
    ((l.compLeftContinuous ℝ Time).continuous.continuousAt.comp hc).add
      ((ContinuousLinearMap.const ℝ Time).continuous.continuousAt.comp (r.continuous.continuousAt.comp continuousAt_snd))
  have iU : ∀ᶠ z in 𝓝 (0:X), U z (clip 0) = z :=
    hi.mono fun z hz => by rw [hU,hz]
  have oU : ∀ᶠ z in 𝓝 (0:X), ∀ t : Time, HasDerivWithinAt (fun s => U z (clip s))
      (F (U z t) + L z) (Icc 0 1) (t:ℝ) := by
    filter_upwards [hode] with z hz t
    simp only [hU]
    have D := HasDerivWithinAt.prodMk (hz t) (hasDerivWithinAt_const (t:ℝ) (Icc 0 1) z.2)
    apply D.congr_deriv
    apply Prod.ext
    · change _ = (A (u z t) - A 0) z.2 + A 0 z.2
      simp
    · change (0:P) = 0 + 0
      simp
  have au := analytic_paths_of_flat_ode af f0 df (analyticAt_id) (L.analyticAt _) rfl (map_zero L)
    U0 cU iU oU
  let ev : C(Time,X) →L[ℝ] E := a ∘L ContinuousMap.evalCLM ℝ (clip 1)
  apply ((ev.analyticAt _).comp au).congr
  exact Eventually.of_forall fun z => congrArg Prod.fst (hU z (clip 1))
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem eventually_scaled {S : E × E → Prop} (h : ∀ᶠ z in 𝓝 0, S z) :
    ∀ᶠ z in 𝓝 (0 : E × E), ∀ t : Time, S (z.1,(t:ℝ) • z.2) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:E×E) hε] with z hz t
  apply he
  simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hz ⊢
  refine ⟨hz.1, ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hz.2
theorem analyticAt_of_radial_ode {μ : E × E → E} {A : E → E →L[ℝ] E}
    (aA : AnalyticAt ℝ A 0) (hm0 : μ 0 = 0) (hc : ContinuousAt μ 0)
    (hi : ∀ᶠ x in 𝓝 (0:E), μ (x,0) = x)
    (hd : ∀ᶠ z in 𝓝 (0:E×E), ∀ t : Time,
      HasDerivAt (fun s : ℝ => μ (z.1,s • z.2)) (A (μ (z.1,(t:ℝ) • z.2)) z.2) (t:ℝ)) :
    AnalyticAt ℝ μ 0 := by
  let path (z : E × E) (t : Time) := μ (z.1,(t:ℝ) • z.2)
  have cc : ∀ᶠ z in 𝓝 (0:E×E), Continuous (path z) := by
    filter_upwards [hd] with z hz
    exact continuous_iff_continuousAt.mpr fun t =>
      (hz t).continuousAt.comp continuous_subtype_val.continuousAt
  classical
  let u (z : E × E) : C(Time,E) := if h : Continuous (path z) then ⟨path z,h⟩ else 0
  have hhU : ∀ᶠ z in 𝓝 (0:E×E), ∀ t, u z t = μ (z.1,(t:ℝ) • z.2) :=
    cc.mono fun z hz t => by simp [u,hz,path]
  have u0 : u 0 = 0 := by
    ext t
    simpa [show μ (0,0) = 0 from hm0] using hhU.self_of_nhds t
  have cu : ContinuousAt u 0 := by
    rw [ContinuousAt,u0,Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ p in 𝓝 (0:E×E), ‖μ p‖ < ε / 2 := by
      simpa [hm0] using (Metric.tendsto_nhds.mp hc.tendsto (ε/2) (half_pos hε))
    filter_upwards [hhU,eventually_scaled hsmall] with z he hz
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => by rw [he]; exact (hz t).le
  have init : ∀ᶠ z in 𝓝 (0:E×E), u z (clip 0) = z.1 := by
    filter_upwards [hhU, continuous_fst.continuousAt.tendsto.eventually hi] with z he hz
    simpa [he,clip,Set.coe_projIcc] using hz
  have ode : ∀ᶠ z in 𝓝 (0:E×E), ∀ t : Time,
      HasDerivWithinAt (fun s => u z (clip s)) (A (u z t) z.2) (Icc 0 1) (t:ℝ) := by
    filter_upwards [hhU,hd] with z he hz t
    rw [he t]
    apply (hz t).hasDerivWithinAt.congr_of_mem _ t.property
    intro s hs
    rw [he]
    simp [clip, Set.coe_projIcc, max_eq_right hs.1, min_eq_right hs.2]
  apply (analytic_time_one_logarithmic_ode aA u0 cu init ode).congr
  filter_upwards [hhU] with z he
  simpa [clip, Set.coe_projIcc] using he (clip 1)
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology NormedSpace
open scoped ContDiff
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def dexp (B : A) : A := ∫ t : ℝ in 0..1, exp ((-t) • B)
@[simp] theorem dexp_zero : dexp (0 : A) = 1 := by simp [dexp]
theorem analyticAt_dexp_zero : AnalyticAt ℝ (dexp : A → A) 0 := by
  obtain ⟨S,hS,he⟩ := exists_analytic_superposition (T := Time) (exp_analytic (𝕂 := ℝ) (0:A))
  let l : A →L[ℝ] C(Time,A) := -ramp
  let J : C(Time,A) →L[ℝ] A := (ContinuousMap.evalCLM ℝ (clip 1)) ∘L volterra
  have hl : AnalyticAt ℝ S (l 0) := by simpa using hS
  have H := (J.analyticAt _).comp (hl.comp (l.analyticAt 0))
  apply H.congr
  have tl : Tendsto l (𝓝 0) (𝓝 0) := by simpa using l.continuous.continuousAt.tendsto (x := 0)
  filter_upwards [tl.eventually he] with B hB
  change (∫ s in 0..(clip 1 : ℝ), S (l B) (clip s)) = _
  have e1 : (clip 1 : ℝ) = 1 := by norm_num [clip, Set.coe_projIcc]
  rw [e1]
  apply intervalIntegral.integral_congr
  intro t ht
  have h : t ∈ Icc (0:ℝ) 1 := by simpa using ht
  change S (l B) (clip t) = exp ((-t) • B)
  rw [hB (clip t)]
  simp [l, clip, Set.coe_projIcc, max_eq_right h.1, min_eq_right h.2, neg_smul]
theorem analyticAt_inverse_dexp_zero : AnalyticAt ℝ (fun x : A => Ring.inverse (dexp x)) 0 := by
  have h : ContDiffAt ℝ ω (Ring.inverse : A → A) (dexp 0) := by
    rw [dexp_zero]
    exact contDiffAt_ringInverse ℝ (1 : Aˣ)
  exact (h.comp 0 analyticAt_dexp_zero.contDiffAt).analyticAt
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
variable {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem analyticAt_product_of_identity_derivative (p : E → G) (q : G → E)
    (p0 : p 0 = 1) (q1 : q 1 = 0) (cp : ContinuousAt p 0) (cq : ContinuousAt q 1)
    (pq : ∀ᶠ g in 𝓝 1, p (q g) = g) (qp : ∀ᶠ v in 𝓝 0, q (p v) = v)
    (line : ∀ (v : E) (s t : ℝ), p ((s+t) • v) = p (s • v) * p (t • v))
    (A : E → E →L[ℝ] E) (hA : AnalyticAt ℝ A 0)
    (hd : ∀ᶠ x in 𝓝 (0:E), HasFDerivAt (fun v => q (p x * p v)) (A x) 0) :
    AnalyticAt ℝ (fun z : E × E => q (p z.1 * p z.2)) 0 := by
  let m (z : E × E) := p z.1 * p z.2
  let μ (z : E × E) := q (m z)
  have m0 : m 0 = 1 := by simp [m,p0]
  have μ0 : μ 0 = 0 := by simp [μ,m0,q1]
  have cm : ContinuousAt m 0 := (ContinuousAt.comp (f := @Prod.fst E E) cp continuousAt_fst).mul
      (ContinuousAt.comp (f := @Prod.snd E E) cp continuousAt_snd)
  have cμ : ContinuousAt μ 0 := (show ContinuousAt q (m 0) by rw [m0]; exact cq).comp cm
  have hi : ∀ᶠ x in 𝓝 (0:E), μ (x,0) = x := qp.mono fun x hx => by simpa [μ,m,p0] using hx
  apply analyticAt_of_radial_ode hA μ0 cμ hi
  have tm : Tendsto m (𝓝 0) (𝓝 1) := by simpa only [m0] using cm.tendsto
  have tμ : Tendsto μ (𝓝 0) (𝓝 0) := by simpa only [μ0] using cμ.tendsto
  have good := eventually_scaled ((tm.eventually pq).and (tμ.eventually hd))
  filter_upwards [good] with z hz t
  let w := μ (z.1,(t:ℝ) • z.2)
  have hw : p w = m (z.1,(t:ℝ) • z.2) := (hz t).1
  have dw : HasFDerivAt (fun v => q (p w * p v)) (A w) (((t:ℝ) - t) • z.2) := by
    simpa using (hz t).2
  have ds := dw.comp_hasDerivAt (t:ℝ) (((hasDerivAt_id' (t:ℝ)).sub_const (t:ℝ)).smul_const z.2)
  have eq : (fun s : ℝ => q (p w * p ((s-t) • z.2))) = fun s => μ (z.1,s • z.2) := by
    funext s
    rw [hw]
    change q ((p z.1 * p ((t:ℝ) • z.2)) * _) = q (p z.1 * p (s • z.2))
    rw [mul_assoc, ← line]
    congr 4
    abel
  simpa only [Function.comp_def, one_smul, eq] using! ds
theorem analyticAt_product_of_logarithmic_derivative (p : E → G) (q : G → E)
    (p0 : p 0 = 1) (q1 : q 1 = 0) (cp : ContinuousAt p 0) (cq : ContinuousAt q 1)
    (pq : ∀ᶠ g in 𝓝 1, p (q g) = g) (qp : ∀ᶠ v in 𝓝 0, q (p v) = v)
    (line : ∀ (v : E) (s t : ℝ), p ((s+t) • v) = p (s • v) * p (t • v))
    (ad : E →L[ℝ] (E →L[ℝ] E))
    (hd : ∀ᶠ x in 𝓝 (0:E), HasFDerivAt (fun v => q (p x * p v)) (Ring.inverse (dexp (ad x))) 0) :
    AnalyticAt ℝ (fun z : E × E => q (p z.1 * p z.2)) 0 :=
  analyticAt_product_of_identity_derivative p q p0 q1 cp cq pq qp line _
    (analyticAt_inverse_dexp_zero.comp_of_eq (ad.analyticAt 0) (map_zero ad)) hd
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
open scoped Pointwise ContDiff Manifold
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable {n : ℕ}
theorem admits_of_local_analytic (a : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin n)))
    (hs : 1 ∈ a.source) (h0 : a 1 = 0)
    (hmul : ContDiffAt ℝ ω (fun z : (EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n)) => a (a.symm z.1 * a.symm z.2)) (0,0))
    (hinv : ContDiffAt ℝ ω (fun z : (EuclideanSpace ℝ (Fin n)) => a (a.symm z)⁻¹) 0)
    (hconj : ∀ g : G, ContDiffAt ℝ ω (fun z : (EuclideanSpace ℝ (Fin n)) => a (g * a.symm z * g⁻¹)) 0) :
    AdmitsLieGroupStructure G := by
  let E := EuclideanSpace ℝ (Fin n)
  have a0 : a.symm 0 = 1 := h0 ▸ a.left_inv hs
  have ca : ContinuousAt a.symm 0 := a.continuousAt_symm (h0 ▸ a.map_source hs)
  let M := fun z : E × E => a (a.symm z.1 * a.symm z.2)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hmul.eventually (by simp))
  let B := a.source ∩ a ⁻¹' (U ∩ V)
  have b1 : B ∈ 𝓝 (1:G) := inter_mem (a.open_source.mem_nhds hs) <|
    (a.continuousAt hs).preimage_mem_nhds (h0 ▸ inter_mem hU hV)
  obtain ⟨W,hw,_,wins,wW⟩ := exists_closed_nhds_one_inv_eq_mul_subset b1
  have w1 := mem_of_mem_nhds hw
  have wB : W ⊆ B := fun z hz => wW ⟨z,hz,1,w1,mul_one _⟩
  have invW {z : G} (hz : z ∈ W) : z⁻¹ ∈ W := by
    rw [← wins]
    exact Set.inv_mem_inv.mpr hz
  let b := a.restrOpen (interior W) isOpen_interior
  let ch (g : G) := ((Homeomorph.mulLeft g).symm.toOpenPartialHomeomorph).trans b
  have cf (g h : G) : ch g h = a (g⁻¹*h) := rfl
  have ci (g : G) (v : E) : (ch g).symm v = g*a.symm v := rfl
  have csrc {g h : G} (hh : h ∈ (ch g).source) : g⁻¹*h ∈ W := interior_subset hh.2.2
  have center (g : G) : ch g g = 0 := by simp [cf,h0]
  let inst : ChartedSpace E G :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun g => ⟨mem_univ _, by
        change g⁻¹*g ∈ a.source ∩ interior W
        simpa using And.intro hs (mem_interior_iff_mem_nhds.mpr hw)⟩
      chart_mem_atlas := fun g => mem_range_self g }
  have man : IsManifold (𝓡 n) ω G := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩ u hu
    have hgt : u ∈ (ch g).target := hu.1.1
    have hu₂ : a.symm u ∈ W := by simpa [ci] using csrc ((ch g).map_target hgt)
    have hu₁ : h⁻¹*(g*a.symm u) ∈ W := by simpa [ci] using csrc hu.1.2
    have hshift : h⁻¹*g ∈ B := wW ⟨_,hu₁,_,invW hu₂,by group⟩
    have aur : a (a.symm u) = u := by simpa [cf,ci] using (ch g).right_inv hgt
    have hVu : u ∈ V := aur ▸ (wB hu₂).2.2
    have hd : ContDiffAt ℝ ω M (a (h⁻¹*g),u) := hUV ⟨hshift.2.1,hVu⟩
    have sd := hd.comp u
      (show ContDiffAt ℝ ω (fun z : E => (a (h⁻¹*g), z)) u from
        contDiffAt_const.prodMk contDiffAt_id)
    change ContDiffWithinAt ℝ ω (fun v => ch h ((ch g).symm v)) _ u
    simpa [M,cf,ci,Function.comp_def,a.left_inv hshift.1,mul_assoc] using sd.contDiffWithinAt
  have lig : LieGroup (𝓡 n) ω G := {
    contMDiff_mul := by
      intro x
      apply contMDiffAt_iff.mpr
      refine ⟨continuous_mul.continuousAt,?_⟩
      change ContDiffWithinAt ℝ ω
        (fun z : E × E => ch (x.1*x.2) ((ch x.1).symm z.1 * (ch x.2).symm z.2)) _
        (ch x.1 x.1,ch x.2 x.2)
      rw [center,center]
      let c (v : E) := x.2⁻¹ * a.symm v * x.2
      have ce : c 0 = 1 := by simp [c,a0]
      have cc : ContinuousAt c 0 := (continuousAt_const.mul ca).mul continuousAt_const
      have hsc : ContDiffAt ℝ ω (a ∘ c) 0 := by simpa [c,Function.comp_def] using hconj x.2⁻¹
      let P (z : E × E) := (a (c z.1), z.2)
      have hp : ContDiffAt ℝ ω P (0,0) :=
        (hsc.comp (0,0) contDiffAt_fst).prodMk contDiffAt_snd
      have hp0 : P (0,0) = (0,0) := by simp [P,ce,h0]
      have hm : ContDiffAt ℝ ω (M ∘ P) (0,0) := (hp0.symm ▸ hmul).comp (0,0) hp
      apply ContDiffAt.contDiffWithinAt
      apply hm.congr_of_eventuallyEq
      have ev0 : ∀ᶠ u in 𝓝 (0:E), c u ∈ a.source :=
        cc.preimage_mem_nhds (ce.symm ▸ a.open_source.mem_nhds hs)
      have proj : Tendsto (Prod.fst : E × E → E) (𝓝 ((0:E), (0:E))) (𝓝 (0:E)) :=
        continuousAt_fst
      have ev := proj.eventually ev0
      filter_upwards [ev] with z hz
      simp only [cf,ci,Function.comp_apply,M,P,a.left_inv hz]
      congr 1
      dsimp [c]
      group
    contMDiff_inv := by
      intro x
      apply contMDiffAt_iff.mpr
      refine ⟨continuous_inv.continuousAt,?_⟩
      change ContDiffWithinAt ℝ ω (fun z : E => ch x⁻¹ (((ch x).symm z)⁻¹)) _ (ch x x)
      rw [center]
      let j (z : E) := a (a.symm z)⁻¹
      have hj : j 0 = 0 := by simp [j,a0,h0]
      have h := (hj.symm ▸ hconj x).comp 0 hinv
      apply ContDiffAt.contDiffWithinAt
      apply h.congr_of_eventuallyEq
      have ev : ∀ᶠ z in 𝓝 (0:E), (a.symm z)⁻¹ ∈ a.source :=
        ca.inv.preimage_mem_nhds (by simpa [a0] using a.open_source.mem_nhds hs)
      filter_upwards [ev] with z hz
      simp [cf,ci,j,a.left_inv hz,mul_assoc] }
  exact admitsLieGroupStructure_of_lieGroup (n := n)
theorem admits_of_exponential_germ (a : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin n)))
    (hs : 1 ∈ a.source) (h0 : a 1 = 0)
    (hmul : AnalyticAt ℝ (fun z : (EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n)) => a (a.symm z.1 * a.symm z.2)) (0,0))
    (hinv : ∀ᶠ u in 𝓝 (0:(EuclideanSpace ℝ (Fin n))), a.symm (-u) = (a.symm u)⁻¹)
    (hconj : ∀ g : G, ∃ A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)),
      ∀ᶠ u in 𝓝 (0:(EuclideanSpace ℝ (Fin n))), a.symm (A u) = g * a.symm u * g⁻¹) :
    AdmitsLieGroupStructure G := by
  let E := EuclideanSpace ℝ (Fin n)
  have zero_mem : (0:E) ∈ a.target := h0 ▸ a.map_source hs
  have ht := a.open_target.mem_nhds zero_mem
  apply admits_of_local_analytic a hs h0 hmul.contDiffAt
  · apply (contDiffAt_id.neg : ContDiffAt ℝ ω (fun u : E => -u) 0).congr_of_eventuallyEq
    have hneg : ∀ᶠ u : E in 𝓝 0, -u ∈ a.target :=
      (continuous_neg.continuousAt (x := (0:E))).preimage_mem_nhds (by simpa using ht)
    filter_upwards [hinv,hneg] with u hu htu
    exact hu ▸ a.right_inv htu
  · intro g
    obtain ⟨A,hA⟩ := hconj g
    apply A.contDiff.contDiffAt.congr_of_eventuallyEq
    have hAt : ∀ᶠ u in 𝓝 (0:E), A u ∈ a.target :=
      A.continuous.continuousAt.preimage_mem_nhds (by simpa using ht)
    filter_upwards [hA,hAt] with u hu htu
    exact hu ▸ a.right_inv htu
end AlmostConnected.Recognition
end
end
section
open Topology
namespace HSFormal
def NoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ W ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ W → S = ⊥
end HSFormal
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped ContDiff
structure WeakGleasonNorm (G : Type*) [Group G] [TopologicalSpace G] where
  N : G → ℝ
  C : ℝ
  two_le_C : 2 ≤ C
  map_one : N 1 = 0
  map_inv : ∀ g, N g⁻¹ = N g
  mul_le : ∀ g h, N (g * h) ≤ N g + N h
  eq_one : ∀ g, N g = 0 → g = 1
  continuous : Continuous N
  small_subset : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, {g | N g < r} ⊆ U
  escape : ∀ (g : G) (n : ℕ), (n : ℝ) * N g ≤ C⁻¹ → (n : ℝ) * N g ≤ C * N (g ^ n)
structure GleasonNorm (G : Type*) [Group G] [TopologicalSpace G] extends WeakGleasonNorm G where
  commutator : ∀ g h, N g ≤ C⁻¹ → N h ≤ C⁻¹ → N (g⁻¹ * h⁻¹ * g * h) ≤ C * N g * N h
namespace WeakGleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G)
theorem nonneg (g : G) : 0 ≤ 𝒩.N g := by
  have h := 𝒩.mul_le g g⁻¹
  rw [mul_inv_cancel, 𝒩.map_one, 𝒩.map_inv] at h
  linarith
theorem C_pos : 0 < 𝒩.C := by linarith [𝒩.two_le_C]
theorem one_le_C : 1 ≤ 𝒩.C := by linarith [𝒩.two_le_C]
theorem C_inv_pos : 0 < 𝒩.C⁻¹ := inv_pos.2 𝒩.C_pos
theorem C_inv_le_half : 𝒩.C⁻¹ ≤ 1 / 2 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) 𝒩.two_le_C
theorem C_inv_le_one : 𝒩.C⁻¹ ≤ 1 := 𝒩.C_inv_le_half.trans (by norm_num)
@[simp] theorem N_one : 𝒩.N 1 = 0 := 𝒩.map_one
@[simp] theorem N_inv (g : G) : 𝒩.N g⁻¹ = 𝒩.N g := 𝒩.map_inv g
theorem N_eq_zero {g : G} : 𝒩.N g = 0 ↔ g = 1 :=
  ⟨𝒩.eq_one g, fun h => h ▸ 𝒩.map_one⟩
theorem N_pos {g : G} (hg : g ≠ 1) : 0 < 𝒩.N g :=
  (𝒩.nonneg g).lt_of_ne (fun h => hg (𝒩.eq_one g h.symm))
theorem N_mul_le (g h : G) : 𝒩.N (g * h) ≤ 𝒩.N g + 𝒩.N h := 𝒩.mul_le g h
theorem N_pow_le (g : G) (n : ℕ) : 𝒩.N (g ^ n) ≤ n * 𝒩.N g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc 𝒩.N (g ^ n * g) ≤ 𝒩.N (g ^ n) + 𝒩.N g := 𝒩.mul_le _ _
      _ ≤ n * 𝒩.N g + 𝒩.N g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * 𝒩.N g := by push_cast; ring
theorem N_zpow_le (g : G) (n : ℤ) : 𝒩.N (g ^ n) ≤ |(n : ℝ)| * 𝒩.N g := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using 𝒩.N_pow_le g m
  · simpa using 𝒩.N_pow_le g m
theorem N_list_prod_le (l : List G) : 𝒩.N l.prod ≤ (l.map 𝒩.N).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    linarith [𝒩.mul_le a l.prod]
theorem abs_sub_le (g h : G) : |𝒩.N g - 𝒩.N h| ≤ 𝒩.N (g⁻¹ * h) := by
  have h1 := 𝒩.mul_le g (g⁻¹ * h)
  have h2 := 𝒩.mul_le h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : 𝒩.N (h⁻¹ * g) = 𝒩.N (g⁻¹ * h) := by rw [← 𝒩.map_inv]; group
  rw [abs_le]; constructor <;> linarith
theorem escape' {g : G} {n : ℕ} (h : (n : ℝ) * 𝒩.N g ≤ 𝒩.C⁻¹) :
    (n : ℝ) * 𝒩.N g / 𝒩.C ≤ 𝒩.N (g ^ n) := by
  rw [div_le_iff₀ 𝒩.C_pos, mul_comm (𝒩.N _)]; exact 𝒩.escape g n h
def d (g h : G) : ℝ := 𝒩.N (g⁻¹ * h)
theorem d_def (g h : G) : 𝒩.d g h = 𝒩.N (g⁻¹ * h) := rfl
theorem d_nonneg (g h : G) : 0 ≤ 𝒩.d g h := 𝒩.nonneg _
@[simp] theorem d_self (g : G) : 𝒩.d g g = 0 := by simp [d]
theorem d_comm (g h : G) : 𝒩.d g h = 𝒩.d h g := by
  rw [d, d, ← 𝒩.map_inv]; group
theorem d_triangle (g h k : G) : 𝒩.d g k ≤ 𝒩.d g h + 𝒩.d h k := by
  have := 𝒩.mul_le (g⁻¹ * h) (h⁻¹ * k)
  rwa [show g⁻¹ * h * (h⁻¹ * k) = g⁻¹ * k by group] at this
@[simp] theorem d_mul_left (k g h : G) : 𝒩.d (k * g) (k * h) = 𝒩.d g h := by
  rw [d, d]; congr 1; group
@[simp] theorem d_one_left (g : G) : 𝒩.d 1 g = 𝒩.N g := by simp [d]
@[simp] theorem d_one_right (g : G) : 𝒩.d g 1 = 𝒩.N g := by simp [d]
@[simp] theorem d_self_mul (g h : G) : 𝒩.d g (g * h) = 𝒩.N h := by simp [d]
@[simp] theorem d_mul_self (g h : G) : 𝒩.d (g * h) g = 𝒩.N h := by
  rw [d_comm]; simp [d]
theorem d_eq_zero {g h : G} : 𝒩.d g h = 0 ↔ g = h := by
  rw [d, 𝒩.N_eq_zero, inv_mul_eq_one]
theorem d_le_sum (P : ℕ → G) (n : ℕ) :
    𝒩.d (P 0) (P n) ≤ ∑ i ∈ Finset.range n, 𝒩.d (P i) (P (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (𝒩.d_triangle _ (P n) _).trans (by linarith)
theorem isOpen_setOf_lt (r : ℝ) : IsOpen {g | 𝒩.N g < r} :=
  isOpen_lt 𝒩.continuous continuous_const
theorem isClosed_setOf_le (r : ℝ) : IsClosed {g | 𝒩.N g ≤ r} :=
  isClosed_le 𝒩.continuous continuous_const
theorem setOf_lt_mem_nhds {r : ℝ} (hr : 0 < r) : {g | 𝒩.N g < r} ∈ 𝓝 (1 : G) :=
  (𝒩.isOpen_setOf_lt r).mem_nhds (by simpa using hr)
theorem setOf_le_mem_nhds {r : ℝ} (hr : 0 < r) : {g | 𝒩.N g ≤ r} ∈ 𝓝 (1 : G) :=
  Filter.mem_of_superset (𝒩.setOf_lt_mem_nhds hr) fun x (hx : 𝒩.N x < r) => (hx.le : 𝒩.N x ≤ r)
theorem hasBasis_nhds_one :
    (𝓝 (1 : G)).HasBasis (fun r : ℝ => 0 < r) (fun r => {g | 𝒩.N g < r}) :=
  ⟨fun U => ⟨fun hU => 𝒩.small_subset U hU,
    fun ⟨_, hr, h⟩ => Filter.mem_of_superset (𝒩.setOf_lt_mem_nhds hr) h⟩⟩
theorem tendsto_nhds_one_iff {α : Type*} {l : Filter α} {f : α → G} :
    Tendsto f l (𝓝 1) ↔ Tendsto (fun x => 𝒩.N (f x)) l (𝓝 0) := by
  rw [𝒩.hasBasis_nhds_one.tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun r _ => ?_
  simp [abs_of_nonneg (𝒩.nonneg _)]
theorem hasBasis_nhds [IsTopologicalGroup G] (g : G) :
    (𝓝 g).HasBasis (fun r : ℝ => 0 < r) (fun r => {h | 𝒩.d g h < r}) := by
  rw [← map_mul_left_nhds_one g]
  refine (𝒩.hasBasis_nhds_one.map _).to_hasBasis (fun r hr => ⟨r, hr, ?_⟩)
    (fun r hr => ⟨r, hr, ?_⟩)
  · intro h hh; exact ⟨g⁻¹ * h, by simpa [d] using hh, by simp⟩
  · rintro _ ⟨k, hk, rfl⟩; simpa [d] using hk
theorem tendsto_nhds_iff [IsTopologicalGroup G] {α : Type*} {l : Filter α} {f : α → G} {y : G} :
    Tendsto f l (𝓝 y) ↔ Tendsto (fun x => 𝒩.d y (f x)) l (𝓝 0) := by
  rw [(𝒩.hasBasis_nhds y).tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun r _ => ?_
  simp [abs_of_nonneg (𝒩.d_nonneg _ _)]
theorem exists_isCompact_le [LocallyCompactSpace G] : ∃ r₀ > 0, IsCompact {g | 𝒩.N g ≤ r₀} := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨r, hr, hsub⟩ := 𝒩.small_subset K hK
  refine ⟨r / 2, half_pos hr, hKc.of_isClosed_subset (𝒩.isClosed_setOf_le _) ?_⟩
  intro g hg
  exact hsub (show 𝒩.N g < r by have hg' : 𝒩.N g ≤ r / 2 := hg; linarith)
theorem isCompact_setOf_le_of_le {r₀ r : ℝ} (h₀ : IsCompact {g | 𝒩.N g ≤ r₀}) (hr : r ≤ r₀) :
    IsCompact {g | 𝒩.N g ≤ r} :=
  h₀.of_isClosed_subset (𝒩.isClosed_setOf_le r) fun _ hg => le_trans hg hr
theorem N_le_of_pow_le {x : G} {n : ℕ} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hn : 1 ≤ n)
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (x ^ k) ≤ δ) : 𝒩.N x ≤ 𝒩.C * δ / n := by
  have hC := 𝒩.two_le_C
  have hCpos : 0 < 𝒩.C := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 𝒩.N x ≤ δ := by simpa using hx 1 le_rfl hn
  have ha0 := 𝒩.nonneg x
  have hδ0 : 0 ≤ δ := ha0.trans ha
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  set a := 𝒩.N x with ha_def
  set C := 𝒩.C with hC_def
  have hCa0 : 0 < C * a := mul_pos hCpos hpos
  have h2C : 2 * C * δ ≤ C⁻¹ := by
    calc 2 * C * δ ≤ 2 * C * (2 * C ^ 2)⁻¹ := by gcongr
      _ = C⁻¹ := by field_simp
  have hCa : C * a ≤ 1 / 2 := by
    have : C * a ≤ C * δ := by gcongr
    have h1 : C * δ ≤ C⁻¹ / 2 := by linarith
    have h2 : C⁻¹ / 2 ≤ 1 / 4 := by linarith [𝒩.C_inv_le_half]
    linarith
  set q := ⌊(C * a)⁻¹⌋₊ with hq_def
  have hq1 : 1 ≤ q := by
    rw [Nat.one_le_floor_iff]
    rw [le_inv_comm₀ one_pos hCa0]; linarith
  have hqa : (q : ℝ) * a ≤ C⁻¹ := by
    have := Nat.floor_le (inv_nonneg.2 hCa0.le)
    calc (q : ℝ) * a ≤ (C * a)⁻¹ * a := by gcongr
      _ = C⁻¹ := by field_simp
  rcases le_or_gt n q with hnq | hqn
  · have h1 : (n : ℝ) * a ≤ C⁻¹ :=
      le_trans (by gcongr) hqa
    have h2 := 𝒩.escape x n h1
    have h3 := hx n hn le_rfl
    rw [le_div_iff₀ hn']
    nlinarith
  · exfalso
    have h2 := 𝒩.escape x q hqa
    have h3 := hx q hq1 hqn.le
    have h4 : (C * a)⁻¹ < q + 1 := Nat.lt_floor_add_one _
    have h5 : C⁻¹ < (q + 1) * a := by
      calc C⁻¹ = (C * a)⁻¹ * a := by field_simp
        _ < (q + 1) * a := by gcongr
    have h6 : (q : ℝ) * a ≤ C * δ := h2.trans (by gcongr)
    have h7 : δ ≤ C * δ := le_mul_of_one_le_left hδ0 (by linarith)
    nlinarith
theorem N_pow_le_of_pow_le {x : G} {n j : ℕ} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hn : 1 ≤ n)
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (x ^ k) ≤ δ) : 𝒩.N (x ^ j) ≤ j * (𝒩.C * δ / n) :=
  (𝒩.N_pow_le x j).trans (by gcongr; exact 𝒩.N_le_of_pow_le hδ hn hx)
theorem eq_one_of_forall_pow_le {x : G} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hx : ∀ k : ℕ, 𝒩.N (x ^ k) ≤ δ) : x = 1 := by
  by_contra hne
  have hpos := 𝒩.N_pos hne
  obtain ⟨n, hn⟩ := exists_nat_gt (𝒩.C * δ / 𝒩.N x)
  have hn1 : 1 ≤ n := by
    have : 0 ≤ 𝒩.C * δ / 𝒩.N x :=
      div_nonneg (mul_nonneg 𝒩.C_pos.le ((𝒩.nonneg x).trans (by simpa using hx 1))) hpos.le
    exact_mod_cast (show (1 : ℝ) ≤ n by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp only [Nat.cast_zero] at hn; linarith
      · exact_mod_cast h)
  have h := 𝒩.N_le_of_pow_le hδ hn1 (fun k _ _ => hx k)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn'] at h
  linarith
theorem noSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G) :
    NoSmallSubgroups G := by
  have hδ : (0 : ℝ) < (2 * 𝒩.C ^ 2)⁻¹ := by have := 𝒩.C_pos; positivity
  refine ⟨{g | 𝒩.N g < (2 * 𝒩.C ^ 2)⁻¹}, 𝒩.setOf_lt_mem_nhds hδ, fun S hS => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  exact 𝒩.eq_one_of_forall_pow_le le_rfl fun k => (hS (S.pow_mem hx k)).le
def ofLE (C' : ℝ) (hC' : 𝒩.C ≤ C') : WeakGleasonNorm G where
  N := 𝒩.N
  C := C'
  two_le_C := 𝒩.two_le_C.trans hC'
  map_one := 𝒩.map_one
  map_inv := 𝒩.map_inv
  mul_le := 𝒩.mul_le
  eq_one := 𝒩.eq_one
  continuous := 𝒩.continuous
  small_subset := 𝒩.small_subset
  escape g n h := by
    have h' : (n : ℝ) * 𝒩.N g ≤ 𝒩.C⁻¹ := h.trans (inv_anti₀ 𝒩.C_pos hC')
    exact (𝒩.escape g n h').trans (by gcongr; exact 𝒩.nonneg _)
@[simp] theorem ofLE_N (C' : ℝ) (hC' : 𝒩.C ≤ C') : (𝒩.ofLE C' hC').N = 𝒩.N := rfl
@[simp] theorem ofLE_C (C' : ℝ) (hC' : 𝒩.C ≤ C') : (𝒩.ofLE C' hC').C = C' := rfl
def toGleasonNorm {K c : ℝ} (hc : 0 < c)
    (hcomm : ∀ g h, 𝒩.N g ≤ c → 𝒩.N h ≤ c → 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h) :
    GleasonNorm G where
  toWeakGleasonNorm := 𝒩.ofLE (max 𝒩.C (max K c⁻¹)) (le_max_left _ _)
  commutator g h hg hh := by
    simp only [ofLE_N, ofLE_C] at hg hh ⊢
    have hCpos : 0 < max 𝒩.C (max K c⁻¹) := lt_of_lt_of_le 𝒩.C_pos (le_max_left _ _)
    have hcC : (max 𝒩.C (max K c⁻¹))⁻¹ ≤ c := by
      rw [inv_le_comm₀ hCpos hc]; exact (le_max_right _ _).trans' (le_max_right _ _)
    refine (hcomm g h (hg.trans hcC) (hh.trans hcC)).trans ?_
    have hK : K ≤ max 𝒩.C (max K c⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
    have := mul_nonneg (𝒩.nonneg g) (𝒩.nonneg h)
    rw [mul_assoc, mul_assoc]; gcongr
@[simp] theorem toGleasonNorm_N {K c : ℝ} (hc : 0 < c)
    (hcomm : ∀ g h, 𝒩.N g ≤ c → 𝒩.N h ≤ c → 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h) :
    (𝒩.toGleasonNorm hc hcomm).N = 𝒩.N := rfl
theorem continuous_of_mul_le [IsTopologicalGroup G] {N : G → ℝ} (map_inv : ∀ g, N g⁻¹ = N g)
    (mul_le : ∀ g h, N (g * h) ≤ N g + N h) (hN : ∀ r > 0, {g | N g < r} ∈ 𝓝 (1 : G)) :
    Continuous N := by
  refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlim : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    exact Continuous.tendsto' (by fun_prop) g 1 (inv_mul_cancel g)
  filter_upwards [hlim (hN ε hε)] with h hh
  have h1 := mul_le g (g⁻¹ * h)
  have h2 := mul_le h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : N (h⁻¹ * g) = N (g⁻¹ * h) := by rw [← map_inv]; group
  have hh' : N (g⁻¹ * h) < ε := hh
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
end WeakGleasonNorm
structure OneParam (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : ℝ → G
  map_add' : ∀ s t, toFun (s + t) = toFun s * toFun t
  continuous' : Continuous toFun
namespace OneParam
variable {G : Type*} [Group G] [TopologicalSpace G]
instance : FunLike (OneParam G) ℝ G where
  coe := OneParam.toFun
  coe_injective X Y h := by cases X; cases Y; congr
@[simp] theorem toFun_eq_coe (X : OneParam G) : X.toFun = ⇑X := rfl
@[simp] theorem coe_mk (f : ℝ → G) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : OneParam G) = f := rfl
theorem ext {X Y : OneParam G} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h
variable (X : OneParam G)
theorem map_add (s t : ℝ) : X (s + t) = X s * X t := X.map_add' s t
theorem continuous : Continuous X := X.continuous'
@[simp] theorem map_zero : X 0 = 1 := by
  have h := X.map_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)
@[simp] theorem map_neg (t : ℝ) : X (-t) = (X t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← X.map_add, neg_add_cancel, map_zero]
theorem map_sub (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := by
  rw [sub_eq_add_neg, map_add, map_neg]
theorem map_natCast_mul (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, map_add, ih, pow_succ]
theorem map_intCast_mul (n : ℤ) (t : ℝ) : X (n * t) = X t ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using X.map_natCast_mul m t
  · rw [Int.cast_neg, neg_mul, map_neg, Int.cast_natCast, map_natCast_mul, zpow_neg, zpow_natCast]
theorem commute (s t : ℝ) : Commute (X s) (X t) := by
  rw [Commute, SemiconjBy, ← map_add, ← map_add, add_comm]
theorem ext_of_eqOn {X Y : OneParam G} {T : ℝ} (hT : 0 < T) (h : Set.EqOn X Y (Set.Icc (-T) T)) :
    X = Y := by
  apply HSFormal.GY.OneParam.ext
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT.le) hk
  have hmem : t / k ∈ Set.Icc (-T) T := by
    rw [Set.mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT] at hk; linarith
  have ht : t = (k : ℝ) * (t / k) := by field_simp
  rw [ht, map_natCast_mul, map_natCast_mul, h hmem]
end OneParam
structure LocalExpStructure (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  exp : E → G
  continuous_exp : Continuous exp
  exp_add_smul : ∀ (X : E) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  chart : OpenPartialHomeomorph E G
  chart_coe : ⇑chart = exp
  zero_mem_source : (0 : E) ∈ chart.source
  c11 : ∃ δ > 0, ∃ K : ℝ, ∀ X Y : E, ‖X‖ < δ → ‖Y‖ < δ →
    exp X * exp Y ∈ chart.target ∧ ‖chart.symm (exp X * exp Y) - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖
  conj : ∀ g : G, ∃ A : E →L[ℝ] E, ∀ X : E, g * exp X * g⁻¹ = exp (A X)
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
@[simp] theorem exp_zero : S.exp 0 = 1 := by
  have h := S.exp_add_smul 0 0 0
  simp only [add_zero, smul_zero] at h
  exact mul_eq_left.1 h.symm
theorem exp_smul_add (X : E) (s t : ℝ) : S.exp ((s + t) • X) = S.exp (s • X) * S.exp (t • X) :=
  S.exp_add_smul X s t
@[simp] theorem exp_neg (X : E) : S.exp (-X) = (S.exp X)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := S.exp_add_smul X (-1) 1
  simp only [neg_add_cancel, zero_smul, neg_smul, one_smul, exp_zero] at h
  exact h.symm
theorem exp_natCast_smul (n : ℕ) (X : E) : S.exp ((n : ℝ) • X) = S.exp X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, S.exp_add_smul, ih, one_smul, pow_succ]
theorem exp_nsmul (n : ℕ) (X : E) : S.exp (n • X) = S.exp X ^ n := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, exp_natCast_smul]
theorem exp_intCast_smul (n : ℤ) (X : E) : S.exp ((n : ℝ) • X) = S.exp X ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using S.exp_natCast_smul m X
  · rw [Int.cast_neg, neg_smul, exp_neg, Int.cast_natCast, exp_natCast_smul, zpow_neg,
      zpow_natCast]
theorem commute_exp_smul (X : E) (s t : ℝ) : Commute (S.exp (s • X)) (S.exp (t • X)) := by
  rw [Commute, SemiconjBy, ← S.exp_add_smul, ← S.exp_add_smul, add_comm]
def toOneParam (X : E) : OneParam G where
  toFun t := S.exp (t • X)
  map_add' s t := S.exp_add_smul X s t
  continuous' := S.continuous_exp.comp (continuous_id.smul continuous_const)
@[simp] theorem toOneParam_apply (X : E) (t : ℝ) : S.toOneParam X t = S.exp (t • X) := rfl
theorem exp_mem_target {X : E} (hX : X ∈ S.chart.source) : S.exp X ∈ S.chart.target := by
  rw [← S.chart_coe]; exact S.chart.map_source hX
theorem symm_exp {X : E} (hX : X ∈ S.chart.source) : S.chart.symm (S.exp X) = X := by
  rw [← S.chart_coe]; exact S.chart.left_inv hX
theorem exp_symm {y : G} (hy : y ∈ S.chart.target) : S.exp (S.chart.symm y) = y := by
  rw [← S.chart_coe]; exact S.chart.right_inv hy
theorem symm_mem_source {y : G} (hy : y ∈ S.chart.target) : S.chart.symm y ∈ S.chart.source :=
  S.chart.map_target hy
theorem one_mem_target : (1 : G) ∈ S.chart.target := by
  simpa using S.exp_mem_target S.zero_mem_source
@[simp] theorem symm_one : S.chart.symm 1 = 0 := by
  simpa using S.symm_exp S.zero_mem_source
theorem injOn_exp : Set.InjOn S.exp S.chart.source := by
  rw [← S.chart_coe]; exact S.chart.injOn
theorem source_mem_nhds : S.chart.source ∈ 𝓝 (0 : E) :=
  S.chart.open_source.mem_nhds S.zero_mem_source
theorem target_mem_nhds : S.chart.target ∈ 𝓝 (1 : G) :=
  S.chart.open_target.mem_nhds S.one_mem_target
theorem clm_ext {A B : E →L[ℝ] E} (h : ∀ X, S.exp (A X) = S.exp (B X)) : A = B := by
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  have hU : {X : E | A X ∈ S.chart.source ∧ B X ∈ S.chart.source} ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (hA S.source_mem_nhds) (hB S.source_mem_nhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  ext X
  set c : ℝ := ε / (2 * (‖X‖ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcX : c • X ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖X‖ < c * (‖X‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hc_def]; field_simp
      _ < ε := half_lt_self hε
  obtain ⟨h1, h2⟩ := hball hcX
  have := S.injOn_exp h1 h2 (h _)
  rw [map_smul, map_smul] at this
  exact smul_right_injective E hc.ne' this
theorem symm_exp_of_forall_mem_target {W : E}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.exp (s • W) ∈ S.chart.target) :
    S.chart.symm (S.exp W) = W := by
  set T : Set ℝ := {s | S.chart.symm (S.exp (s • W)) = s • W} with hT
  have hray : Continuous fun s : ℝ => s • W := continuous_id.smul continuous_const
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have hc : ContinuousOn (fun s : ℝ => (S.chart.symm (S.exp (s • W)), s • W))
          (Set.Icc 0 1) :=
        (S.chart.continuousOn_symm.comp (S.continuous_exp.comp hray).continuousOn
          fun s hs => h s hs).prodMk hray.continuousOn
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      convert this using 1
      ext s
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff, Set.mem_ofPred_eq]
      exact and_comm
    · simp [hT]
    · rintro x ⟨hxT, hx⟩
      have hxs : x • W ∈ S.chart.source := by
        have hx' : S.chart.symm (S.exp (x • W)) = x • W := hxT
        rw [← hx']; exact S.symm_mem_source (h x (Set.Ico_subset_Icc_self hx))
      have hev : ∀ᶠ s in 𝓝 x, s • W ∈ S.chart.source :=
        hray.continuousAt.preimage_mem_nhds (S.chart.open_source.mem_nhds hxs)
      exact nhdsWithin_le_nhds (hev.mono fun s hs => S.symm_exp hs)
  have h1 : S.chart.symm (S.exp ((1 : ℝ) • W)) = (1 : ℝ) • W := hsub ⟨zero_le_one, le_rfl⟩
  simpa using h1
theorem mem_source_of_forall_mem_target {W : E}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.exp (s • W) ∈ S.chart.target) : W ∈ S.chart.source := by
  rw [← S.symm_exp_of_forall_mem_target h]
  exact S.symm_mem_source (by simpa using h 1 ⟨zero_le_one, le_rfl⟩)
def mu (X Y : E) : E := S.chart.symm (S.exp X * S.exp Y)
theorem mu_def (X Y : E) : S.mu X Y = S.chart.symm (S.exp X * S.exp Y) := rfl
theorem exp_mu {X Y : E} (h : S.exp X * S.exp Y ∈ S.chart.target) :
    S.exp (S.mu X Y) = S.exp X * S.exp Y :=
  S.exp_symm h
def ContDiffMu : Prop :=
  ∃ ρ > 0, ContDiffOn ℝ ∞ (fun p : E × E => S.mu p.1 p.2) (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) ∧
    ∀ X Y : E, ‖X‖ < ρ → ‖Y‖ < ρ → S.exp X * S.exp Y ∈ S.chart.target
theorem trotter (X Y : E) :
    Tendsto (fun n : ℕ => (S.exp ((n : ℝ)⁻¹ • X) * S.exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (S.exp (X + Y))) := by
  obtain ⟨δ, hδ, K, hK⟩ := S.c11
  have h0 : ∀ Z : E, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • Z) atTop (𝓝 0) := fun Z => by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const Z
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • X‖ < δ ∧ ‖(n : ℝ)⁻¹ • Y‖ < δ :=
    ((h0 X).norm.eventually (gt_mem_nhds (by simpa using hδ))).and
      ((h0 Y).norm.eventually (gt_mem_nhds (by simpa using hδ)))
  set Z : ℕ → E := fun n => S.mu ((n : ℝ)⁻¹ • X) ((n : ℝ)⁻¹ • Y) with hZ
  have heq : ∀ᶠ n : ℕ in atTop,
      S.exp ((n : ℝ) • Z n) = (S.exp ((n : ℝ)⁻¹ • X) * S.exp ((n : ℝ)⁻¹ • Y)) ^ n := by
    filter_upwards [hsmall] with n hn
    rw [exp_natCast_smul, hZ, S.exp_mu (hK _ _ hn.1 hn.2).1]
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ) • Z n - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖ * (n : ℝ)⁻¹ := by
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := (hK _ _ hn.1 hn.2).2
    have h2 : (n : ℝ) • Z n - (X + Y) =
        (n : ℝ) • (Z n - ((n : ℝ)⁻¹ • X + (n : ℝ)⁻¹ • Y)) := by
      rw [smul_sub, smul_add, smul_inv_smul₀ hn0.ne', smul_inv_smul₀ hn0.ne']
    rw [h2, norm_smul, Real.norm_of_nonneg hn0.le]
    calc (n : ℝ) * ‖Z n - ((n : ℝ)⁻¹ • X + (n : ℝ)⁻¹ • Y)‖
        ≤ n * (K * ‖(n : ℝ)⁻¹ • X‖ * ‖(n : ℝ)⁻¹ • Y‖) := by gcongr; exact h1
      _ = K * ‖X‖ * ‖Y‖ * (n : ℝ)⁻¹ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn0.le)]
        field_simp
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) • Z n) atTop (𝓝 (X + Y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound ?_
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K * ‖X‖ * ‖Y‖)
  exact ((S.continuous_exp.tendsto _).comp hlim).congr' heq
def chartOfInjOn (exp : E → G) (hexp : Continuous exp) {U : Set E} (hU : IsOpen U)
    (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    OpenPartialHomeomorph E G :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv exp U) hexp.continuousOn
    (by
      show IsOpenMap (U.domRestrict exp)
      intro W hW
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
      have : U.domRestrict exp '' (Subtype.val ⁻¹' V) = exp '' (V ∩ U) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.domRestrict,
          Set.mem_inter_iff]
        constructor
        · rintro ⟨x, hxU, hxV, rfl⟩; exact ⟨x, ⟨hxV, hxU⟩, rfl⟩
        · rintro ⟨x, ⟨hxV, hxU⟩, rfl⟩; exact ⟨x, hxU, hxV, rfl⟩
      rw [this]
      exact hopen _ Set.inter_subset_right (hV.inter hU))
    hU
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem coe_chartOfInjOn (exp : E → G) (hexp : Continuous exp) {U : Set E} (hU : IsOpen U)
    (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    ⇑(chartOfInjOn exp hexp hU hinj hopen) = exp := rfl
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem chartOfInjOn_source (exp : E → G) (hexp : Continuous exp) {U : Set E}
    (hU : IsOpen U) (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    (chartOfInjOn exp hexp hU hinj hopen).source = U := rfl
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem chartOfInjOn_target (exp : E → G) (hexp : Continuous exp) {U : Set E}
    (hU : IsOpen U) (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    (chartOfInjOn exp hexp hU hinj hopen).target = exp '' U := rfl
def transport {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') :
    LocalExpStructure G E' where
  exp X := S.exp (e.symm X)
  continuous_exp := S.continuous_exp.comp e.symm.continuous
  exp_add_smul X s t := by simp only [map_smul]; exact S.exp_add_smul _ s t
  chart := e.symm.toHomeomorph.transOpenPartialHomeomorph S.chart
  chart_coe := by ext X; simp [S.chart_coe]
  zero_mem_source := by simpa using S.zero_mem_source
  c11 := by
    obtain ⟨δ, hδ, K, hK⟩ := S.c11
    set a := ‖(e.symm : E' →L[ℝ] E)‖ + 1 with ha
    have ha0 : 0 < a := by positivity
    have hsmall : ∀ X : E', ‖X‖ < δ / a → ‖e.symm X‖ ≤ a * ‖X‖ ∧ ‖e.symm X‖ < δ := fun X hX => by
      have h1 : ‖e.symm X‖ ≤ a * ‖X‖ :=
        ((e.symm : E' →L[ℝ] E).le_opNorm X).trans (by gcongr; linarith)
      refine ⟨h1, h1.trans_lt ?_⟩
      rwa [lt_div_iff₀ ha0, mul_comm] at hX
    refine ⟨δ / a, by positivity, ‖(e : E →L[ℝ] E')‖ * |K| * a ^ 2, fun X Y hX hY => ?_⟩
    obtain ⟨hX1, hX2⟩ := hsmall X hX
    obtain ⟨hY1, hY2⟩ := hsmall Y hY
    obtain ⟨h1, h2⟩ := hK _ _ hX2 hY2
    refine ⟨by simpa using h1, ?_⟩
    have heq : e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y))) - (X + Y) =
        e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y)) := by
      simp
    change ‖e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y))) - (X + Y)‖ ≤ _
    rw [heq]
    calc ‖e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y))‖
        ≤ ‖(e : E →L[ℝ] E')‖ *
            ‖S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y)‖ :=
          (e : E →L[ℝ] E').le_opNorm _
      _ ≤ ‖(e : E →L[ℝ] E')‖ * (|K| * (a * ‖X‖) * (a * ‖Y‖)) := by
          gcongr
          refine h2.trans ?_
          gcongr
          · exact le_abs_self K
      _ = ‖(e : E →L[ℝ] E')‖ * |K| * a ^ 2 * ‖X‖ * ‖Y‖ := by ring
  conj g := by
    obtain ⟨A, hA⟩ := S.conj g
    exact ⟨(e : E →L[ℝ] E').comp (A.comp (e.symm : E' →L[ℝ] E)), fun X => by simp [hA]⟩
@[simp] theorem transport_exp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃L[ℝ] E') (X : E') : (S.transport e).exp X = S.exp (e.symm X) := rfl
end LocalExpStructure
end HSFormal.GY
end
end
section
open Set Filter Topology
open scoped ContDiff
namespace AlmostConnected.Recognition
theorem admits_of_analytic_mu {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {n : ℕ}
    (S : HSFormal.GY.LocalExpStructure G (EuclideanSpace ℝ (Fin n)))
    (hm : AnalyticAt ℝ S.mu.uncurry (0,0)) : AdmitsLieGroupStructure G := by
  have zero_mem := S.zero_mem_source
  have hs : (1:G) ∈ S.chart.target := S.exp_zero ▸ S.exp_mem_target zero_mem
  have h0 : S.chart.symm 1 = 0 := S.exp_zero ▸ S.symm_exp zero_mem
  apply admits_of_exponential_germ S.chart.symm hs h0
  · simpa only [OpenPartialHomeomorph.symm_symm,S.chart_coe,Function.uncurry_def,HSFormal.GY.LocalExpStructure.mu_def] using hm
  · exact .of_forall fun x => by simpa only [OpenPartialHomeomorph.symm_symm,S.chart_coe] using S.exp_neg x
  · intro g
    obtain ⟨A,hA⟩ := S.conj g
    exact ⟨A,.of_forall fun x => by simpa only [OpenPartialHomeomorph.symm_symm,S.chart_coe] using (hA x).symm⟩
end AlmostConnected.Recognition
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology Manifold
open scoped ContDiff Manifold
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
def AdAux (g : G) : E →L[ℝ] E := Classical.choose (S.conj g)
theorem AdAux_spec (g : G) (X : E) : g * S.exp X * g⁻¹ = S.exp (S.AdAux g X) :=
  Classical.choose_spec (S.conj g) X
theorem AdAux_eq {g : G} {A : E →L[ℝ] E} (hA : ∀ X, g * S.exp X * g⁻¹ = S.exp (A X)) :
    S.AdAux g = A :=
  S.clm_ext fun X => by rw [← AdAux_spec, hA]
theorem AdAux_one : S.AdAux 1 = 1 :=
  S.AdAux_eq fun X => by simp
theorem AdAux_mul (g h : G) : S.AdAux (g * h) = S.AdAux g * S.AdAux h :=
  S.AdAux_eq fun X => by
    rw [mul_apply_eq_comp, ← AdAux_spec, ← AdAux_spec]
    group
def AdHom : G →* (E →L[ℝ] E) where
  toFun := S.AdAux
  map_one' := S.AdAux_one
  map_mul' := S.AdAux_mul
def Ad : G →* (E →L[ℝ] E)ˣ := S.AdHom.toHomUnits
@[simp] theorem coe_Ad (g : G) : (S.Ad g : E →L[ℝ] E) = S.AdAux g := rfl
theorem coe_Ad_inv (g : G) : ((S.Ad g)⁻¹ : (E →L[ℝ] E)ˣ) = S.Ad g⁻¹ := (map_inv S.Ad g).symm
theorem Ad_spec (g : G) (X : E) : g * S.exp X * g⁻¹ = S.exp ((S.Ad g : E →L[ℝ] E) X) :=
  S.AdAux_spec g X
theorem Ad_eq {g : G} {A : E →L[ℝ] E} (hA : ∀ X, g * S.exp X * g⁻¹ = S.exp (A X)) :
    (S.Ad g : E →L[ℝ] E) = A :=
  S.AdAux_eq hA
theorem Ad_mul_apply (g h : G) (X : E) :
    (S.Ad (g * h) : E →L[ℝ] E) X = (S.Ad g : E →L[ℝ] E) ((S.Ad h : E →L[ℝ] E) X) := by
  rw [map_mul, Units.val_mul, mul_apply_eq_comp]
section Continuity
variable [IsTopologicalGroup G]
theorem tendsto_Ad_apply_of_forall_mem_source {Y : E}
    (hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • Y ∈ S.chart.source) :
    Tendsto (fun g => (S.Ad g : E →L[ℝ] E) Y) (𝓝 1) (𝓝 Y) := by
  have hcont : Continuous fun p : G × ℝ => p.1 * S.exp (p.2 • Y) * p.1⁻¹ := by
    have : Continuous fun p : G × ℝ => S.exp (p.2 • Y) :=
      S.continuous_exp.comp (continuous_snd.smul continuous_const)
    exact (continuous_fst.mul this).mul continuous_fst.inv
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g * S.exp (s • Y) * g⁻¹ ∈ S.chart.target := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hmem : (1 : G) * S.exp (s • Y) * (1 : G)⁻¹ ∈ S.chart.target := by
      simpa using S.exp_mem_target (hY s hs)
    exact hcont.continuousAt.preimage_mem_nhds (S.chart.open_target.mem_nhds hmem)
  have heq : ∀ᶠ g in 𝓝 (1 : G),
      S.chart.symm (g * S.exp Y * g⁻¹) = (S.Ad g : E →L[ℝ] E) Y := by
    filter_upwards [hev] with g hg
    rw [Ad_spec]
    refine S.symm_exp_of_forall_mem_target fun s hs => ?_
    rw [← map_smul, ← Ad_spec]
    exact hg s hs
  have hY1 : S.exp Y ∈ S.chart.target :=
    S.exp_mem_target (by simpa using hY 1 ⟨zero_le_one, le_rfl⟩)
  have hlim : Tendsto (fun g : G => g * S.exp Y * g⁻¹) (𝓝 1) (𝓝 (S.exp Y)) := by
    have : Continuous fun g : G => g * S.exp Y * g⁻¹ := by fun_prop
    simpa using this.tendsto (1 : G)
  have h2 := (S.chart.continuousAt_symm hY1).tendsto.comp hlim
  rw [S.symm_exp (by simpa using hY 1 ⟨zero_le_one, le_rfl⟩)] at h2
  exact h2.congr' heq
theorem tendsto_Ad_apply_one (X : E) :
    Tendsto (fun g => (S.Ad g : E →L[ℝ] E) X) (𝓝 1) (𝓝 X) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 S.source_mem_nhds
  set c : ℝ := r / (2 * (‖X‖ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcX : ‖c • X‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖X‖ < c * (‖X‖ + 1) := by gcongr; linarith
      _ = r / 2 := by rw [hc_def]; field_simp
      _ < r := half_lt_self hr
  have hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • (c • X) ∈ S.chart.source := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖c • X‖ ≤ 1 * ‖c • X‖ := by gcongr; exact hs.2
      _ < r := by rwa [one_mul]
  have h := (S.tendsto_Ad_apply_of_forall_mem_source hY).const_smul c⁻¹
  simp only [map_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  exact h
theorem continuous_Ad_apply (X : E) : Continuous fun g => (S.Ad g : E →L[ℝ] E) X := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have h1 : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have : Continuous fun g : G => g₀⁻¹ * g := by fun_prop
    simpa using this.tendsto g₀
  have h2 := ((S.Ad g₀ : E →L[ℝ] E).continuous.tendsto X).comp
    ((S.tendsto_Ad_apply_one X).comp h1)
  refine h2.congr fun g => ?_
  simp only [Function.comp_apply]
  rw [← Ad_mul_apply, mul_inv_cancel_left]
variable [FiniteDimensional ℝ E]
theorem continuous_Ad : Continuous fun g => (S.Ad g : E →L[ℝ] E) :=
  continuous_clm_apply.2 S.continuous_Ad_apply
theorem continuous_Ad_units : Continuous S.Ad := by
  refine Units.continuous_iff.2 ⟨S.continuous_Ad, ?_⟩
  have : (fun g => ((S.Ad g)⁻¹ : (E →L[ℝ] E)ˣ).val) = fun g => (S.Ad g⁻¹ : E →L[ℝ] E) := by
    funext g; rw [coe_Ad_inv]
  rw [this]
  exact S.continuous_Ad.comp continuous_inv
end Continuity
section Hadamard
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance completeSpaceOfFD : CompleteSpace E := FiniteDimensional.complete ℝ E
def AdLine (X : E) : ContinuousMonoidHom (Multiplicative ℝ) (E →L[ℝ] E)ˣ where
  toFun t := S.Ad (S.exp (Multiplicative.toAdd t • X))
  map_one' := by simp
  map_mul' s t := by simp only [toAdd_mul, S.exp_add_smul, map_mul]
  continuous_toFun :=
    S.continuous_Ad_units.comp (S.continuous_exp.comp (continuous_toAdd.smul continuous_const))
end Hadamard
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology NormedSpace MeasureTheory
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem exists_generator (f : ℝ → A) (hf : Continuous f) (f0 : f 0 = 1)
    (hm : ∀ s t, f (s+t) = f s * f t) :
    ∃ a : A, ∀ t : ℝ, f t = exp (t • a) := by
  let g (t : ℝ) := ∫ u in 0..t, f u
  have hg (t : ℝ) : HasDerivAt g (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have tau : Tendsto (fun r : ℝ => r⁻¹ • g r) (𝓝[≠] 0) (𝓝 1) := by
    simpa [g,f0] using (hg 0).tendsto_slope_zero
  obtain ⟨r,hr⟩ := (tau.eventually (Units.isOpen.mem_nhds (isUnit_one : IsUnit (1:A)))).exists
  let w := hr.unit
  have hw : (w:A) = r⁻¹ • g r := hr.unit_spec
  have identity (t : ℝ) : f t * (w:A) = r⁻¹ • (g (t+r) - g t) := by
    rw [hw, mul_smul_comm]
    congr 1
    have h := (ContinuousLinearMap.mul ℝ A (f t)).intervalIntegral_comp_comm (μ := volume) (hf.intervalIntegrable 0 r)
    change (∫ x in 0..r, f t * f x) = f t * g r at h
    rw [← h]
    simp_rw [← hm]
    change _ = (∫ x in 0..(t+r), f x) - ∫ x in 0..t, f x
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simpa [add_comm t] using intervalIntegral.integral_comp_add_right (a := 0) (b := r) f t
  have ident (t : ℝ) : f t = (r⁻¹ • (g (t+r) - g t)) * (↑w⁻¹ : A) := by
    rw [← identity, mul_assoc, Units.mul_inv, mul_one]
  have dif : Differentiable ℝ f := by
    intro t
    have h := (((hg (t+r)).scomp (h := fun s : ℝ => s+r) t ((hasDerivAt_id' t).add_const r)).sub (hg t))
    have h' := (h.const_smul r⁻¹).mul_const (↑w⁻¹ : A)
    exact h'.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall (fun s => ident s))
  let a := deriv f 0
  have d0 : HasDerivAt f a 0 := (dif 0).hasDerivAt
  have da (t : ℝ) : HasDerivAt f (f t * a) t := by
    have d : HasDerivAt f a (t-t) := by simpa using d0
    have h := ((d.scomp (h := fun s : ℝ => s-t) t ((hasDerivAt_id' t).sub_const t)).const_mul (f t))
    apply (show HasDerivAt (fun s => f t * f (s-t)) (f t * a) t from by simpa using! h).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by change f s = f t * f (s-t); rw [← hm]; congr 1; abel
  let k (t : ℝ) := f t * exp (t • (-a))
  have dk (t : ℝ) : HasDerivAt k 0 t := by
    have d := (da t).mul (hasDerivAt_exp_smul_const' (-a) t)
    simpa [k,mul_assoc, Pi.mul_def] using! d
  have one (t : ℝ) : k t = 1 := by
    simpa [k,f0] using is_const_of_deriv_eq_zero (fun s => (dk s).differentiableAt)
      (fun s => (dk s).deriv) t 0
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine ⟨a, fun t => ?_⟩
  have h := congrArg (fun z : A => z * exp (t • a)) (one t)
  change f t * exp (t • -a) * exp (t • a) = 1 * exp (t • a) at h
  simpa only [smul_neg, mul_assoc, ← exp_add_of_commute (Commute.refl (t • a)).neg_left,
    neg_add_cancel, exp_zero, mul_one, one_mul] using h
theorem generator_unique {a b : A} (h : ∀ t : ℝ, exp (t • a) = exp (t • b)) : a = b := by
  have d := (hasDerivAt_exp_smul_const a (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (h t).symm)
  simpa using d.unique (hasDerivAt_exp_smul_const b (0:ℝ))
end AlmostConnected.Recognition
end
end
section
open Filter Topology NormedSpace
namespace AlmostConnected.Recognition
theorem banach_trotter {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
    [CompleteSpace A] (a b : A) (t : ℝ) :
    Tendsto (fun n : ℕ => (exp ((t / n) • a) * exp ((t / n) • b))^n)
      atTop (𝓝 (exp (t • (a+b)))) := by
  let e := ContinuousLinearEquiv.refl ℝ A
  have he : HasStrictFDerivAt exp (e : A →L[ℝ] A) (0:A) := hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp e 0
  have l1 : L (1:A) = 0 := by simpa [L] using he.localInverse_apply_image
  have ld : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (1:A) := by
    simpa [L,e] using he.to_localInverse.hasFDerivAt
  have right : ∀ᶠ z : A in 𝓝 1, exp (L z) = z := by simpa [L] using he.eventually_right_inverse
  let g (s : ℝ) := exp (s • (t • a)) * exp (s • (t • b))
  have g0 : g 0 = 1 := by simp [g]
  have dg : HasDerivAt g (t • (a+b)) 0 := by
    simpa [g,smul_add,add_comm,Pi.mul_def] using ((hasDerivAt_exp_smul_const (t • a) (0:ℝ)).mul
      (hasDerivAt_exp_smul_const (t • b) (0:ℝ)))
  have dlog : HasDerivAt (fun s => L (g s)) (t • (a+b)) 0 := by
    have d : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (g 0) := g0.symm ▸ ld
    simpa [Function.comp_def] using d.comp_hasDerivAt 0 dg
  have tau : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [hn.ne']
  have scale : Tendsto (fun n : ℕ => (n:ℝ) • L (g (n:ℝ)⁻¹)) atTop (𝓝 (t • (a+b))) := by
    simpa [Function.comp_def,g0,l1] using dlog.tendsto_slope_zero.comp tau
  have eqs := (dg.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin tau)).eventually
    (g0.symm ▸ right)
  apply (exp_continuous.continuousAt.tendsto.comp scale).congr'
  filter_upwards [eqs] with n hn
  change exp ((n:ℝ) • L (g (n:ℝ)⁻¹)) = _
  rw [Nat.cast_smul_eq_nsmul ℝ, exp_nsmul]
  rw [show exp (L (g (n:ℝ)⁻¹)) = g (n:ℝ)⁻¹ from hn]
  simp [g,smul_smul,div_eq_mul_inv,mul_comm]
end AlmostConnected.Recognition
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : LocalExpStructure G E)
section Hadamard
local instance completeSpaceAdjoint : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
theorem exists_Ad_exp_smul (X : E) :
    ∃ a : E →L[ℝ] E, ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a) := by
  let f (t : ℝ) : E →L[ℝ] E := S.Ad (S.exp (t • X))
  apply AlmostConnected.Recognition.exists_generator f
  · exact S.continuous_Ad.comp (S.continuous_exp.comp (continuous_id.smul continuous_const))
  · simpa [f] using S.AdAux_one
  · intro s t; simpa [f,S.exp_add_smul] using S.AdAux_mul (S.exp (s • X)) (S.exp (t • X))
def adFun (X : E) : E →L[ℝ] E := Classical.choose (S.exists_Ad_exp_smul X)
theorem Ad_exp_smul_adFun (X : E) (t : ℝ) :
    (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • S.adFun X) :=
  Classical.choose_spec (S.exists_Ad_exp_smul X) t
theorem adFun_eq {X : E} {a : E →L[ℝ] E}
    (ha : ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a)) :
    S.adFun X = a :=
  AlmostConnected.Recognition.generator_unique fun t => by rw [← Ad_exp_smul_adFun, ha]
theorem adFun_smul (c : ℝ) (X : E) : S.adFun (c • X) = c • S.adFun X :=
  S.adFun_eq fun t => by rw [smul_smul, Ad_exp_smul_adFun, smul_smul]
theorem adFun_add (X Y : E) : S.adFun (X + Y) = S.adFun X + S.adFun Y := by
  refine S.adFun_eq fun t => ?_
  have h1 := (S.continuous_Ad.tendsto _).comp (S.trotter (t • X) (t • Y))
  have h2 := AlmostConnected.Recognition.banach_trotter (S.adFun X) (S.adFun Y) t
  have heq : (fun n : ℕ => (NormedSpace.exp ((t / n) • S.adFun X) *
      NormedSpace.exp ((t / n) • S.adFun Y)) ^ n) =
      (fun g : G => (S.Ad g : E →L[ℝ] E)) ∘ fun n : ℕ =>
        (S.exp ((n : ℝ)⁻¹ • t • X) * S.exp ((n : ℝ)⁻¹ • t • Y)) ^ n := by
    funext n
    simp only [Function.comp_apply, map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul,
      smul_smul, Ad_exp_smul_adFun]
    rw [div_eq_inv_mul]
  rw [heq] at h2
  simpa only [smul_add] using tendsto_nhds_unique h1 h2
def ad : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := S.adFun
      map_add' := S.adFun_add
      map_smul' := S.adFun_smul }
theorem ad_apply (X : E) : S.ad X = S.adFun X := rfl
theorem Ad_exp_smul (X : E) (t : ℝ) :
    (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • S.ad X) :=
  S.Ad_exp_smul_adFun X t
theorem Ad_exp (X : E) : (S.Ad (S.exp X) : E →L[ℝ] E) = NormedSpace.exp (S.ad X) := by
  simpa using S.Ad_exp_smul X 1
theorem ad_eq {X : E} {a : E →L[ℝ] E}
    (ha : ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a)) : S.ad X = a :=
  S.adFun_eq ha
theorem exp_mul_exp_mul_exp_neg (X Y : E) :
    S.exp X * S.exp Y * S.exp (-X) = S.exp (NormedSpace.exp (S.ad X) Y) := by
  rw [exp_neg, Ad_spec, Ad_exp]
end Hadamard
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology MeasureTheory
open scoped ContDiff
theorem tendsto_riemannSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : ℝ → V} (hF : Continuous F) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, F (j / n)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, F t)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le ((inv_pos.2 hη).trans hN) hNn
  have h1n : (n : ℝ)⁻¹ < η := by
    rw [inv_lt_comm₀ hn0 hη]; exact lt_of_lt_of_le hN hNn
  set a : ℕ → ℝ := fun j => j / n with ha_def
  have hint : ∀ k < n, IntervalIntegrable F volume (a k) (a (k + 1)) :=
    fun k _ => hF.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, div_self hn0.ne']
  rw [ha0, han] at hsum
  rw [← hsum, dist_eq_norm, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hlen : ∀ j : ℕ, a (j + 1) - a j = (n : ℝ)⁻¹ := fun j => by
    simp only [a]; push_cast; field_simp; ring
  calc ‖∑ j ∈ Finset.range n, ((n : ℝ)⁻¹ • F (j / n) - ∫ x in a j..a (j + 1), F x)‖
      ≤ ∑ j ∈ Finset.range n, ‖(n : ℝ)⁻¹ • F (j / n) - ∫ x in a j..a (j + 1), F x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, ε / 2 * (n : ℝ)⁻¹ := by
        gcongr with j hj
        have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
        have hconst : (n : ℝ)⁻¹ • F (j / n) = ∫ _ in a j..a (j + 1), F (j / n) := by
          rw [intervalIntegral.integral_const, hlen]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hF.intervalIntegrable _ _)]
        have hle : a j ≤ a (j + 1) := by linarith [hlen j, inv_pos.2 hn0]
        calc _ ≤ ε / 2 * |a (j + 1) - a j| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
              rw [Set.uIoc_of_le hle] at hx
              obtain ⟨hx1, hx2⟩ := hx
              have hx1' : (j : ℝ) / n < x := hx1
              have hx2' : x ≤ ((j + 1 : ℕ) : ℝ) / n := hx2
              have hj0 : (0 : ℝ) ≤ j / n := by positivity
              have hjx : x - j / n ≤ (n : ℝ)⁻¹ := by
                have := hlen j; simp only [a] at this; linarith
              have hx1n : x ≤ 1 := by
                refine hx2'.trans ?_
                rw [div_le_one hn0]; push_cast; exact hj'
              rw [← dist_eq_norm]
              refine (hunif (j / n) ⟨hj0, ?_⟩ x ⟨by linarith, hx1n⟩ ?_).le
              · linarith
              · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ = ε / 2 * (n : ℝ)⁻¹ := by rw [hlen, abs_of_pos (inv_pos.2 hn0)]
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self hε
theorem inv_pow_mul_mul_pow {M : Type*} [Group M] (a b : M) (n : ℕ) :
    a⁻¹ ^ n * (a * b) ^ n = ((List.range n).reverse.map fun j => a⁻¹ ^ j * b * a ^ j).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ← ih, pow_succ, pow_succ' (a * b)]
    generalize (a * b) ^ n = c
    rw [inv_pow]
    group
theorem norm_list_sum_le' {V : Type*} [SeminormedAddCommGroup V] (l : List V) :
    ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (by linarith)
theorem list_sum_map_range {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    ((List.range n).reverse.map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [List.map_reverse, List.sum_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
theorem prod_estimate : ∃ ε > 0, ∃ A ≥ 0, ∀ l : List E, (l.map (‖·‖)).sum ≤ ε →
    (l.map S.exp).prod ∈ S.chart.target ∧
      ‖S.chart.symm (l.map S.exp).prod - l.sum‖ ≤ A * (l.map (‖·‖)).sum ^ 2 := by
  obtain ⟨δ, hδ, K, hK⟩ := S.c11
  set A : ℝ := 2 * (|K| + 1) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (δ / 4) A⁻¹, by positivity, A, hA0.le, fun l => ?_⟩
  induction l with
  | nil => intro _; simp [S.one_mem_target]
  | cons Z l ih =>
    intro hσ
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hσ ⊢
    set σ' := (l.map (‖·‖)).sum with hσ'_def
    have hσ'0 : 0 ≤ σ' := List.sum_nonneg (by simp)
    have hZ0 := norm_nonneg Z
    have hσ' : σ' ≤ min (δ / 4) A⁻¹ := by linarith
    have hσ'δ : σ' ≤ δ / 4 := hσ'.trans (min_le_left _ _)
    have hσ'A : A * σ' ≤ 1 :=
      calc A * σ' ≤ A * A⁻¹ := by gcongr; exact hσ'.trans (min_le_right _ _)
        _ = 1 := mul_inv_cancel₀ hA0.ne'
    obtain ⟨hmem, hbd⟩ := ih hσ'
    set S' := S.chart.symm (l.map S.exp).prod with hS'_def
    have hS' : ‖S'‖ ≤ 2 * σ' := by
      have h1 : ‖S'‖ ≤ ‖S' - l.sum‖ + ‖l.sum‖ := by
        simpa using norm_add_le (S' - l.sum) l.sum
      have h2 := norm_list_sum_le' l
      have h3 : A * σ' ^ 2 ≤ σ' := by nlinarith
      linarith
    have hexpS' : S.exp S' = (l.map S.exp).prod := S.exp_symm hmem
    have hZδ : ‖Z‖ < δ := by
      have : ‖Z‖ ≤ δ / 4 := by linarith [min_le_left (δ / 4) A⁻¹]
      linarith
    have hS'δ : ‖S'‖ < δ := by linarith
    obtain ⟨h1, h2⟩ := hK Z S' hZδ hS'δ
    rw [← hexpS']
    refine ⟨h1, ?_⟩
    have h3 : ‖S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum)‖ ≤
        ‖S.chart.symm (S.exp Z * S.exp S') - (Z + S')‖ + ‖S' - l.sum‖ := by
      rw [show S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum) =
        (S.chart.symm (S.exp Z * S.exp S') - (Z + S')) + (S' - l.sum) by abel]
      exact norm_add_le _ _
    have h4 : K * ‖Z‖ * ‖S'‖ ≤ (|K| + 1) * ‖Z‖ * (2 * σ') := by
      have := le_abs_self K
      have := mul_nonneg hZ0 (norm_nonneg S')
      calc K * ‖Z‖ * ‖S'‖ ≤ (|K| + 1) * ‖Z‖ * ‖S'‖ := by
            rw [mul_assoc, mul_assoc]; gcongr; linarith
        _ ≤ (|K| + 1) * ‖Z‖ * (2 * σ') := by gcongr
    calc ‖S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum)‖
        ≤ (|K| + 1) * ‖Z‖ * (2 * σ') + A * σ' ^ 2 := by linarith
      _ ≤ A * (‖Z‖ + σ') ^ 2 := by
          have hc : 0 ≤ |K| + 1 := by positivity
          rw [hA]
          nlinarith [mul_nonneg hc (mul_nonneg hZ0 hZ0), mul_nonneg hc (mul_nonneg hZ0 hσ'0)]
theorem mu_neg_self (W : E) : S.mu (-W) W = 0 := by
  rw [mu_def, exp_neg, inv_mul_cancel, symm_one]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
local instance completeSpaceOfFD' : CompleteSpace E := FiniteDimensional.complete ℝ E
def Gop (W : E) : E →L[ℝ] E := ∫ t in Set.Icc (0 : ℝ) 1, NormedSpace.exp ((-t) • S.ad W)
theorem continuous_exp_neg_smul_ad (W : E) :
    Continuous fun t : ℝ => NormedSpace.exp ((-t) • S.ad W) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
section Analytic
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
theorem Gop_eq_dexp (T : LocalExpStructure G F) (W : F) :
    T.Gop W = AlmostConnected.Recognition.dexp (T.ad W) := by
  rw [Gop,AlmostConnected.Recognition.dexp,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]
theorem analyticAt_Gop_zero (T : LocalExpStructure G F) : AnalyticAt ℝ T.Gop 0 := by
  have e : T.Gop = AlmostConnected.Recognition.dexp ∘ T.ad := funext T.Gop_eq_dexp
  rw [e]
  exact
    (show AnalyticAt ℝ AlmostConnected.Recognition.dexp (T.ad 0) by simpa using
      (AlmostConnected.Recognition.analyticAt_dexp_zero (A := F →L[ℝ] F))).comp (T.ad.analyticAt 0)
end Analytic
theorem Gop_zero : S.Gop 0 = 1 := by
  simp [Gop]
theorem exists_norm_mu_neg_add_sub_le : ∃ ρ > 0, ∀ W : E, ‖W‖ < ρ → ∃ κ > 0, ∃ C : ℝ,
    ∀ K : E, ‖K‖ < κ → ‖S.mu (-W) (W + K) - S.Gop W K‖ ≤ C * ‖K‖ ^ 2 := by
  obtain ⟨δ, hδ, K₁, hK₁⟩ := S.c11
  obtain ⟨ε, hε, A, hA0, hA⟩ := S.prod_estimate
  refine ⟨δ, hδ, fun W hW => ?_⟩
  set F : ℝ → E →L[ℝ] E := fun s => NormedSpace.exp ((-s) • S.ad W) with hF_def
  have hF : Continuous F := S.continuous_exp_neg_smul_ad W
  obtain ⟨α, hα⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  set α' := max α 1 with hα'_def
  have hα'0 : 0 < α' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hκ0 : 0 < min (ε / α') (δ - ‖W‖) := lt_min (div_pos hε hα'0) (by linarith)
  refine ⟨min (ε / α') (δ - ‖W‖), hκ0, A * α' ^ 2, fun K hK => ?_⟩
  have hKε : α' * ‖K‖ ≤ ε := by
    have := hK.le.trans (min_le_left _ _)
    rw [le_div_iff₀ hα'0] at this; linarith
  have hKδ : ‖W + K‖ < δ := by
    have := hK.trans_le (min_le_right _ _)
    linarith [norm_add_le W K]
  set Z : ℕ → ℕ → E := fun m j => (m : ℝ)⁻¹ • F (j / m) K with hZ_def
  set P : ℕ → G := fun m =>
    S.exp (-W) * (S.exp ((m : ℝ)⁻¹ • W) * S.exp ((m : ℝ)⁻¹ • K)) ^ m with hP_def
  have hP : ∀ m : ℕ, 1 ≤ m → P m = (((List.range m).reverse.map (Z m)).map S.exp).prod := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    set a := S.exp ((m : ℝ)⁻¹ • W)
    set b := S.exp ((m : ℝ)⁻¹ • K)
    have hainv : ∀ j : ℕ, a⁻¹ ^ j = S.exp ((-((j : ℝ) / m)) • W) := fun j => by
      rw [← exp_neg, ← exp_natCast_smul, smul_neg, smul_smul, neg_smul, div_eq_mul_inv]
    have hW' : S.exp (-W) = a⁻¹ ^ m := by
      rw [hainv, div_self hm0, neg_smul, one_smul]
    have hterm : (fun j : ℕ => a⁻¹ ^ j * b * a ^ j) = S.exp ∘ Z m := by
      funext j
      rw [Function.comp_apply, ← inv_inv (a ^ j), ← inv_pow, hainv, Ad_spec, Ad_exp_smul]
      simp only [hZ_def, hF_def, map_smul]
    simp only [hP_def]
    rw [hW', inv_pow_mul_mul_pow, hterm, List.map_map]
  have hσ : ∀ m : ℕ, 1 ≤ m → (((List.range m).reverse.map (Z m)).map (‖·‖)).sum ≤ α' * ‖K‖ := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hbound : ∀ x ∈ ((List.range m).reverse.map (Z m)).map (‖·‖),
        x ≤ (m : ℝ)⁻¹ * (α' * ‖K‖) := by
      intro x hx
      simp only [List.map_map, List.mem_map, List.mem_reverse, List.mem_range,
        Function.comp_apply] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hjm : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hm0]; exact_mod_cast hj.le⟩
      rw [hZ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm0.le)]
      gcongr
      calc ‖F (j / m) K‖ ≤ ‖F (j / m)‖ * ‖K‖ := (F (j / m)).le_opNorm K
        _ ≤ α' * ‖K‖ := by gcongr; exact (hα _ hjm).trans (le_max_left _ _)
    have := List.sum_le_card_nsmul _ _ hbound
    rw [List.length_map, List.length_map, List.length_reverse, List.length_range,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at this
    exact this
  have hsum : ∀ m : ℕ, ((List.range m).reverse.map (Z m)).sum =
      (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, F (j / m) K := by
    intro m
    rw [list_sum_map_range, Finset.smul_sum]
  have hQ : S.exp (-W) * S.exp (W + K) ∈ S.chart.target :=
    (hK₁ (-W) (W + K) (by simpa using hW) hKδ).1
  have hPlim : Tendsto P atTop (𝓝 (S.exp (-W) * S.exp (W + K))) :=
    ((show Continuous fun g : G => S.exp (-W) * g by fun_prop).tendsto _).comp (S.trotter W K)
  have hlogP : Tendsto (fun m => S.chart.symm (P m)) atTop (𝓝 (S.mu (-W) (W + K))) :=
    (S.chart.continuousAt_symm hQ).tendsto.comp hPlim
  have hR : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, F (j / m) K) atTop
      (𝓝 (S.Gop W K)) := by
    have h := tendsto_riemannSum (hF.clm_apply continuous_const : Continuous fun s => F s K)
    rwa [← ContinuousLinearMap.integral_apply (hF.integrableOn_Icc) K] at h
  have hlim := (hlogP.sub hR).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨-, hbd⟩ := hA _ ((hσ m hm).trans hKε)
  rw [← hP m hm, hsum] at hbd
  calc _ ≤ A * ((((List.range m).reverse.map (Z m)).map (‖·‖)).sum) ^ 2 := hbd
    _ ≤ A * (α' * ‖K‖) ^ 2 := by
        gcongr
        · exact List.sum_nonneg (by simp)
        · exact hσ m hm
    _ = A * α' ^ 2 * ‖K‖ ^ 2 := by ring
theorem hasFDerivAt_mu_neg_add : ∃ ρ > 0, ∀ W : E, ‖W‖ < ρ →
    HasFDerivAt (fun K => S.mu (-W) (W + K)) (S.Gop W) 0 := by
  obtain ⟨ρ, hρ, h⟩ := S.exists_norm_mu_neg_add_sub_le
  refine ⟨ρ, hρ, fun W hW => ?_⟩
  obtain ⟨κ, hκ, C, hC⟩ := h W hW
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, add_zero, S.mu_neg_self, sub_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun K : E => ‖K‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hκ] with K hK
  rw [mem_ball_zero_iff] at hK
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC K hK
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology Metric
open scoped ContDiff
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
theorem continuousAt_mu [IsTopologicalGroup G] {p : E × E}
    (hp : S.exp p.1 * S.exp p.2 ∈ S.chart.target) :
    ContinuousAt (fun q : E × E => S.mu q.1 q.2) p := by
  have hc : Continuous fun q : E × E => S.exp q.1 * S.exp q.2 :=
    (S.continuous_exp.comp continuous_fst).mul (S.continuous_exp.comp continuous_snd)
  show ContinuousAt (fun q : E × E => S.chart.symm (S.exp q.1 * S.exp q.2)) p
  exact ContinuousAt.comp (f := fun q : E × E => S.exp q.1 * S.exp q.2)
    (S.chart.continuousAt_symm hp) hc.continuousAt
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance completeSpaceOfFD'' : CompleteSpace E := FiniteDimensional.complete ℝ E
def Gam (Z : E) : E →L[ℝ] E := Ring.inverse (S.Gop Z)
theorem exists_isUnit_Gop : ∃ r > 0, ∀ Z : E, ‖Z‖ < r → IsUnit (S.Gop Z) := by
  have h : S.Gop ⁻¹' {x | IsUnit x} ∈ 𝓝 (0 : E) := by
    refine S.analyticAt_Gop_zero.continuousAt.preimage_mem_nhds ?_
    rw [S.Gop_zero]
    exact Units.isOpen.mem_nhds isUnit_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨r, hr, fun Z hZ => hball (mem_ball_zero_iff.2 hZ)⟩
theorem exists_hasFDerivAt_mu_zero : ∃ ρ₅ > 0, ball (0 : E) ρ₅ ⊆ S.chart.source ∧
    ∀ Z : E, ‖Z‖ < ρ₅ → HasFDerivAt (S.mu Z) (S.Gam Z) 0 := by
  obtain ⟨δ, hδ, K₁, hK₁⟩ := S.c11
  obtain ⟨ρ₂, hρ₂, hG⟩ := S.hasFDerivAt_mu_neg_add
  obtain ⟨ru, hru, hunit⟩ := S.exists_isUnit_Gop
  obtain ⟨rs, hrs, hsrc⟩ := Metric.mem_nhds_iff.1 S.source_mem_nhds
  set r := min (min ρ₂ ru) (min δ rs) with hr_def
  have hr : 0 < r := lt_min (lt_min hρ₂ hru) (lt_min hδ hrs)
  have hrρ₂ : r ≤ ρ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hrru : r ≤ ru := (min_le_left _ _).trans (min_le_right _ _)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hrrs : r ≤ rs := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ball (0 : E) r ⊆ S.chart.source := (ball_subset_ball hrrs).trans hsrc
  refine ⟨r, hr, hsub, fun Z hZ => ?_⟩
  have hZsrc : Z ∈ S.chart.source := hsub (mem_ball_zero_iff.2 hZ)
  set u := (hunit Z (hZ.trans_le hrru)).unit with hu
  have hu' : (u : E →L[ℝ] E) = S.Gop Z := (hunit Z (hZ.trans_le hrru)).unit_spec
  set f' : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hf' : (f' : E →L[ℝ] E) = S.Gop Z := by rw [← hu']; ext x; rfl
  have hf'symm : (f'.symm : E →L[ℝ] E) = S.Gam Z := by
    rw [Gam, ← hu', Ring.inverse_unit]; ext x; rfl
  set g : E → E := fun L => S.mu Z L - Z with hg_def
  have hg0 : g 0 = 0 := by simp [hg_def, mu_def, S.symm_exp hZsrc]
  have hgc : ContinuousAt g 0 := by
    have hmem : S.exp Z * S.exp 0 ∈ S.chart.target := by
      simpa using S.exp_mem_target hZsrc
    have h1 : ContinuousAt (fun L : E => S.mu Z L) 0 :=
      (S.continuousAt_mu (p := (Z, 0)) hmem).comp (continuousAt_const.prodMk continuousAt_id)
    exact h1.sub continuousAt_const
  have hf : HasFDerivAt (fun K => S.mu (-Z) (Z + K)) (f' : E →L[ℝ] E) (g 0) := by
    rw [hg0, hf']; exact hG Z (hZ.trans_le hrρ₂)
  have hfg : ∀ᶠ L in 𝓝 (0 : E), (fun K => S.mu (-Z) (Z + K)) (g L) = L := by
    filter_upwards [ball_mem_nhds (0 : E) (lt_min hδ hrs)] with L hL
    rw [mem_ball_zero_iff] at hL
    have hLδ : ‖L‖ < δ := hL.trans_le (min_le_left _ _)
    have hLsrc : L ∈ S.chart.source := hsrc (mem_ball_zero_iff.2 (hL.trans_le (min_le_right _ _)))
    have hmem := (hK₁ Z L (hZ.trans_le hrδ) hLδ).1
    simp only [hg_def, add_sub_cancel]
    rw [mu_def, S.exp_mu hmem, exp_neg, inv_mul_cancel_left, S.symm_exp hLsrc]
  have hg := HasFDerivAt.of_local_left_inverse hgc hf hfg
  rw [hf'symm] at hg
  have := hg.add_const Z
  simpa [hg_def] using this
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped Pointwise
section EscNorm
variable {G : Type*} [Group G]
open Classical in
def escNorm (U : Set G) (g : G) : ℝ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U then ((Nat.find h : ℕ) : ℝ)⁻¹ else 0
variable {U V : Set G} {g : G}
theorem escNorm_cases (U : Set G) (g : G) :
    (escNorm U g = 0 ∧ ∀ n : ℕ, 1 ≤ n → g ^ n ∈ U) ∨
      ∃ m : ℕ, 1 ≤ m ∧ g ^ m ∉ U ∧ (∀ i : ℕ, 1 ≤ i → i < m → g ^ i ∈ U) ∧
        escNorm U g = (m : ℝ)⁻¹ := by
  classical
  by_cases h : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U
  · right
    obtain ⟨h1, h2⟩ := Nat.find_spec h
    refine ⟨Nat.find h, h1, h2, fun i hi hlt => ?_, ?_⟩
    · by_contra hi'
      exact Nat.find_min h hlt ⟨hi, hi'⟩
    · simp only [escNorm, h, ↓reduceDIte]
  · left
    push Not at h
    have h' : ¬ ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U := by push Not; exact h
    refine ⟨?_, h⟩
    simp only [escNorm, h', ↓reduceDIte]
theorem escNorm_nonneg (U : Set G) (g : G) : 0 ≤ escNorm U g := by
  rcases escNorm_cases U g with ⟨h, -⟩ | ⟨m, -, -, -, h⟩
  · rw [h]
  · rw [h]; positivity
theorem escNorm_le_one (U : Set G) (g : G) : escNorm U g ≤ 1 := by
  rcases escNorm_cases U g with ⟨h, -⟩ | ⟨m, hm, -, -, h⟩
  · rw [h]; exact zero_le_one
  · rw [h]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
theorem escNorm_le_iff {c : ℝ} (hc : 0 ≤ c) :
    escNorm U g ≤ c ↔ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * c < 1 → g ^ i ∈ U := by
  rcases escNorm_cases U g with ⟨h, hall⟩ | ⟨m, hm, hgm, hlt, h⟩
  · rw [h]
    exact ⟨fun _ i hi _ => hall i hi, fun _ => hc⟩
  · rw [h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    constructor
    · intro hle i hi hic
      refine hlt i hi ?_
      by_contra hmi
      push Not at hmi
      have h1 : (1 : ℝ) ≤ m * c := by
        rw [inv_le_iff_one_le_mul₀' hm'] at hle; exact hle
      have h2 : (m : ℝ) * c ≤ i * c := by gcongr
      linarith
    · intro hall
      by_contra hlt'
      push Not at hlt'
      apply hgm
      refine hall m hm ?_
      rw [← one_div, lt_div_iff₀ hm'] at hlt'
      linarith [mul_comm c (m : ℝ)]
theorem escNorm_le_inv_iff (n : ℕ) :
    escNorm U g ≤ ((n : ℝ) + 1)⁻¹ ↔ ∀ i ∈ Finset.Icc 1 n, g ^ i ∈ U := by
  rw [escNorm_le_iff (by positivity)]
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← div_eq_mul_inv, div_lt_one hn]
  constructor
  · rintro h ⟨hi, hin⟩; exact h hi (by exact_mod_cast Nat.lt_succ_of_le hin)
  · rintro h hi hin
    exact h ⟨hi, Nat.le_of_lt_succ (by exact_mod_cast hin)⟩
theorem pow_mem_of_mul_escNorm_lt {i : ℕ} (hi : 1 ≤ i) (h : (i : ℝ) * escNorm U g < 1) :
    g ^ i ∈ U :=
  (escNorm_le_iff (escNorm_nonneg U g)).1 le_rfl i hi h
theorem inv_le_escNorm_of_pow_notMem {q : ℕ} (hq : 1 ≤ q) (h : g ^ q ∉ U) :
    (q : ℝ)⁻¹ ≤ escNorm U g := by
  by_contra hlt
  push Not at hlt
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply h
  refine pow_mem_of_mul_escNorm_lt hq ?_
  rw [← one_div, lt_div_iff₀ hq'] at hlt
  linarith [mul_comm (escNorm U g) (q : ℝ)]
theorem escNorm_eq_one_of_notMem (h : g ∉ U) : escNorm U g = 1 :=
  le_antisymm (escNorm_le_one U g) (by
    simpa using inv_le_escNorm_of_pow_notMem (q := 1) le_rfl (by simpa using h))
theorem mem_of_escNorm_lt_one (h : escNorm U g < 1) : g ∈ U := by
  simpa using pow_mem_of_mul_escNorm_lt (U := U) (g := g) (i := 1) le_rfl (by simpa using h)
theorem escNorm_of_forall_pow_mem (h : ∀ n : ℕ, 1 ≤ n → g ^ n ∈ U) : escNorm U g = 0 :=
  le_antisymm ((escNorm_le_iff le_rfl).2 fun i hi _ => h i hi) (escNorm_nonneg U g)
theorem escNorm_one (h : (1 : G) ∈ U) : escNorm U (1 : G) = 0 :=
  escNorm_of_forall_pow_mem fun n _ => by simpa using h
theorem escNorm_anti (h : U ⊆ V) (g : G) : escNorm V g ≤ escNorm U g :=
  (escNorm_le_iff (escNorm_nonneg U g)).2 fun _ hi hic => h (pow_mem_of_mul_escNorm_lt hi hic)
theorem escNorm_inv_le (hU : U⁻¹ = U) (g : G) : escNorm U g⁻¹ ≤ escNorm U g := by
  refine (escNorm_le_iff (escNorm_nonneg U g)).2 fun i hi hic => ?_
  have h := pow_mem_of_mul_escNorm_lt hi hic
  rw [inv_pow, ← Set.mem_inv, hU]
  simpa using h
theorem escNorm_inv (hU : U⁻¹ = U) (g : G) : escNorm U g⁻¹ = escNorm U g :=
  le_antisymm (escNorm_inv_le hU g) (by simpa using escNorm_inv_le hU g⁻¹)
theorem le_mul_escNorm_add {f A c : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : ℕ, 1 ≤ n → (∀ i : ℕ, 1 ≤ i → i < n → g ^ i ∈ U) → f ≤ A / n + c) :
    f ≤ A * escNorm U g + c := by
  rcases escNorm_cases U g with ⟨he, hall⟩ | ⟨m, hm, -, hlt, he⟩
  · rw [he, mul_zero, zero_add]
    by_contra hfc
    push Not at hfc
    obtain ⟨n, hn⟩ := exists_nat_gt (A / (f - c))
    have hfc' : 0 < f - c := by linarith
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hA hfc'.le) hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have h1 := h n hn1 fun i hi _ => hall i hi
    rw [div_lt_iff₀ hfc'] at hn
    have h2 : A / n < f - c := by rw [div_lt_iff₀ hn0]; linarith
    linarith
  · rw [he, ← div_eq_mul_inv]
    exact h m hm hlt
theorem escNorm_lt_iff {c : ℝ} (hc : 0 < c) :
    escNorm U g < c ↔ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * c ≤ 1 → g ^ i ∈ U := by
  rcases escNorm_cases U g with ⟨h, hall⟩ | ⟨m, hm, hgm, hlt, h⟩
  · rw [h]
    exact ⟨fun _ i hi _ => hall i hi, fun _ => hc⟩
  · rw [h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [inv_lt_iff_one_lt_mul₀' hm']
    constructor
    · intro hlt1 i hi hic
      refine hlt i hi ?_
      by_contra hmi
      push Not at hmi
      have h2 : (m : ℝ) * c ≤ i * c := by gcongr
      linarith
    · intro hall
      by_contra hle
      push Not at hle
      exact hgm (hall m hm hle)
section Topology
variable [TopologicalSpace G] [ContinuousMul G]
theorem setOf_escNorm_le_mem_nhds (hU : U ∈ 𝓝 (1 : G)) {c : ℝ} (hc : 0 < c) :
    {g : G | escNorm U g ≤ c} ∈ 𝓝 (1 : G) := by
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ i ∈ Finset.range (⌊c⁻¹⌋₊ + 1), g ^ i ∈ U := by
    rw [Finset.eventually_all]
    intro i _
    have ht : Tendsto (fun g : G => g ^ i) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow i).tendsto (1 : G)
    exact ht hU
  filter_upwards [hev] with g hg
  show escNorm U g ≤ c
  rw [escNorm_le_iff hc.le]
  intro i _ hic
  refine hg i (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
  rw [Nat.le_floor_iff (inv_nonneg.2 hc.le), ← one_div, le_div_iff₀ hc]
  exact hic.le
end Topology
end EscNorm
structure NSSBase (G : Type*) [Group G] [TopologicalSpace G] where
  Ub : Set G
  isOpen : IsOpen Ub
  one_mem : (1 : G) ∈ Ub
  inv_eq : Ub⁻¹ = Ub
  isCompact_closure : IsCompact (closure Ub)
  pow_closed : ∀ g : G, (∀ n : ℕ, g ^ n ∈ closure Ub) → g = 1
theorem exists_nssBase {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (h : NoSmallSubgroups G) : Nonempty (NSSBase G) := by
  obtain ⟨W, hW, hWS⟩ := h
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  set V : Set G := interior K ∩ (interior K)⁻¹ with hV
  have hVo : IsOpen V := isOpen_interior.inter isOpen_interior.inv
  have h1K : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have h1 : (1 : G) ∈ V := ⟨h1K, by simpa using h1K⟩
  have hVinv : V⁻¹ = V := by
    rw [hV, Set.inter_inv, inv_inv, Set.inter_comm]
  have hVK : closure V ⊆ K :=
    closure_minimal (Set.inter_subset_left.trans interior_subset) hKc.isClosed
  refine ⟨⟨V, hVo, h1, hVinv, hKc.of_isClosed_subset isClosed_closure hVK, fun g hg => ?_⟩⟩
  have hsub : (Subgroup.zpowers g : Set G) ⊆ W := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    apply hKW
    apply hVK
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hg n
    · have h' : (g ^ n)⁻¹ ∈ (closure V)⁻¹ := by simpa using hg n
      rw [inv_closure, hVinv] at h'
      simpa using h'
  exact Subgroup.zpowers_eq_bot.1 (hWS _ hsub)
namespace NSSBase
variable {G : Type*} [Group G] [TopologicalSpace G] (B : NSSBase G)
theorem one_mem_closure : (1 : G) ∈ closure B.Ub := subset_closure B.one_mem
theorem mem_nhds : B.Ub ∈ 𝓝 (1 : G) := B.isOpen.mem_nhds B.one_mem
theorem eq_one_of_escNorm_eq_zero {U : Set G} (hU : U ⊆ B.Ub) {g : G} (h : escNorm U g = 0) :
    g = 1 := by
  apply B.pow_closed
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using B.one_mem_closure
  · exact subset_closure (hU (pow_mem_of_mul_escNorm_lt hn (by rw [h]; simp)))
theorem escNorm_pos {U : Set G} (hU : U ⊆ B.Ub) {g : G} (hg : g ≠ 1) : 0 < escNorm U g :=
  (escNorm_nonneg U g).lt_of_ne fun h => hg (B.eq_one_of_escNorm_eq_zero hU h.symm)
variable [IsTopologicalGroup G]
theorem exists_pow_mem {U V : Set G} (hU : U ⊆ B.Ub) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ m : ℕ, ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ m → g ^ i ∈ U) → g ∈ V := by
  by_contra hcon
  push Not at hcon
  choose x hxU hxV using hcon
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hatTop : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  have hle : (↑(𝒰.map x) : Filter G) ≤ 𝓟 (closure B.Ub) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hatTop (eventually_ge_atTop 1)] with m hm
    exact subset_closure (hU (by simpa using hxU m 1 le_rfl hm))
  obtain ⟨y, -, hy⟩ := B.isCompact_closure.ultrafilter_le_nhds _ hle
  have hy' : Tendsto x 𝒰 (𝓝 y) := by rwa [Ultrafilter.coe_map] at hy
  have hpow : ∀ n : ℕ, y ^ n ∈ closure B.Ub := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using B.one_mem_closure
    · refine closure_mono hU (mem_closure_of_tendsto (hy'.pow n) ?_)
      filter_upwards [hatTop (eventually_ge_atTop n)] with m hm using hxU m n hn hm
  have hy1 : y = 1 := B.pow_closed y hpow
  have hyV : y ∈ closure (interior V)ᶜ :=
    mem_closure_of_tendsto hy' (Eventually.of_forall fun m h => hxV m (interior_subset h))
  rw [isOpen_interior.isClosed_compl.closure_eq, hy1] at hyV
  exact hyV (mem_interior_iff_mem_nhds.2 hV)
theorem exists_pow_mem' {U V : Set G} (hU : U ⊆ B.Ub) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ m : ℕ, ∀ g : G, (∀ i ∈ Finset.Icc 1 m, g ^ i ∈ U) → g ∈ V := by
  obtain ⟨m, hm⟩ := B.exists_pow_mem hU hV
  exact ⟨m, fun g hg => hm g fun i hi him => hg i (Finset.mem_Icc.2 ⟨hi, him⟩)⟩
theorem escNorm_le {U U' : Set G} (hU : U ⊆ B.Ub) (hU' : U' ∈ 𝓝 (1 : G)) :
    ∃ c ≥ (1 : ℝ), ∀ g : G, escNorm U' g ≤ c * escNorm U g := by
  obtain ⟨m, hm⟩ := B.exists_pow_mem hU hU'
  refine ⟨(m : ℝ) + 1, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], fun g => ?_⟩
  have he := escNorm_nonneg U g
  rw [escNorm_le_iff (by positivity)]
  intro j hj hjc
  apply hm
  intro i hi him
  rw [← pow_mul]
  refine pow_mem_of_mul_escNorm_lt (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
  have hi' : (i : ℝ) ≤ m + 1 := by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith
  calc ((j * i : ℕ) : ℝ) * escNorm U g = j * (i * escNorm U g) := by push_cast; ring
    _ ≤ j * ((m + 1) * escNorm U g) := by gcongr
    _ = j * ((m + 1) * escNorm U g) := rfl
    _ < 1 := by linarith
end NSSBase
end HSFormal.GY
end
end
section
namespace HSFormal.GY
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise
section Generic
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
theorem abs_integral_le_mul_measure {F : α → ℝ} {S : Set α} {c : ℝ} (hμS : μ S ≠ ∞)
    (hF : ∀ y ∈ S, |F y| ≤ c) (h0 : ∀ y ∉ S, F y = 0) :
    |∫ y, F y ∂μ| ≤ c * (μ S).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hμS.lt_top fun y hy => by
    rw [Real.norm_eq_abs]; exact hF y hy
theorem integrable_of_bdd_of_notMem_eq_zero {f : α → ℝ} {S : Set α} {a : ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ a) (hμS : μ S ≠ ∞) (h0 : ∀ y ∉ S, f y = 0) :
    Integrable f μ :=
  (Measure.integrableOn_of_bounded (M := a) hμS hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
    ).integrable_of_forall_notMem_eq_zero h0
end Generic
section Diff
variable {G : Type*} [Group G]
def ldiff (g : G) (f : G → ℝ) : G → ℝ := fun x => f x - f (g⁻¹ * x)
@[simp] theorem ldiff_apply (g : G) (f : G → ℝ) (x : G) : ldiff g f x = f x - f (g⁻¹ * x) := rfl
@[simp] theorem ldiff_one (f : G → ℝ) : ldiff 1 f = 0 := by
  ext x; simp [ldiff]
theorem ldiff_eq_zero_of_notMem {f : G → ℝ} {S : Set G} (hS : ∀ y ∉ S, f y = 0) {g y : G}
    (h1 : y ∉ S) (h2 : y ∉ g • S) : ldiff g f y = 0 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at h2
  simp [hS y h1, hS _ h2]
theorem ldiff_mul_apply (g h : G) (f : G → ℝ) (x : G) :
    ldiff (g * h) f x = ldiff g f x + ldiff h f (g⁻¹ * x) := by
  simp only [ldiff, mul_inv_rev, mul_assoc]; ring
theorem ldiff_inv_apply (g : G) (f : G → ℝ) (x : G) :
    ldiff g⁻¹ f x = -ldiff g f (g * x) := by
  simp [ldiff]
theorem ldiff_sub (g : G) (f₁ f₂ : G → ℝ) : ldiff g (f₁ - f₂) = ldiff g f₁ - ldiff g f₂ := by
  ext x; simp [ldiff]; ring
theorem ldiff_pow_apply_eq_sum (g : G) (f : G → ℝ) (n : ℕ) (x : G) :
    ldiff (g ^ n) f x = ∑ i ∈ Finset.range n, ldiff g f ((g ^ i)⁻¹ * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ldiff_mul_apply, ih, Finset.sum_range_succ]
theorem ldiff_pow_apply (g : G) (f : G → ℝ) (n : ℕ) (x : G) :
    ldiff (g ^ n) f x
      = n * ldiff g f x - ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g f) x := by
  have h1 : ∑ i ∈ Finset.range n, ldiff (g ^ i) (ldiff g f) x
      = ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g f) x := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]; simp
  rw [← h1, ldiff_pow_apply_eq_sum]
  simp only [ldiff_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring
theorem ldiff_commutator_apply (g h : G) (f : G → ℝ) (x : G) :
    ldiff (g⁻¹ * h⁻¹ * g * h) f (g⁻¹ * h⁻¹ * x)
      = ldiff h (ldiff g f) x - ldiff g (ldiff h f) x := by
  have e1 : (g⁻¹ * h⁻¹ * g * h)⁻¹ * (g⁻¹ * h⁻¹ * x) = h⁻¹ * g⁻¹ * x := by group
  rw [ldiff_apply, e1]
  simp only [ldiff_apply, mul_assoc]
  ring
end Diff
section TNorm
variable {G : Type*} [Group G]
noncomputable def tnorm (φ : G → ℝ) (g : G) : ℝ := ⨆ x, |ldiff g φ x|
variable {φ : G → ℝ} {B : ℝ}
theorem tnorm_def (φ : G → ℝ) (g : G) : tnorm φ g = ⨆ x, |ldiff g φ x| := rfl
theorem abs_ldiff_le (hB : ∀ x, |φ x| ≤ B) (g x : G) : |ldiff g φ x| ≤ 2 * B := by
  rw [ldiff_apply]
  linarith [abs_sub (φ x) (φ (g⁻¹ * x)), hB x, hB (g⁻¹ * x)]
theorem bddAbove_ldiff (hB : ∀ x, |φ x| ≤ B) (g : G) :
    BddAbove (range fun x => |ldiff g φ x|) :=
  ⟨2 * B, by rintro _ ⟨x, rfl⟩; exact abs_ldiff_le hB g x⟩
theorem abs_ldiff_le_tnorm (hB : ∀ x, |φ x| ≤ B) (g x : G) : |ldiff g φ x| ≤ tnorm φ g :=
  le_ciSup (bddAbove_ldiff hB g) x
theorem tnorm_le {g : G} {c : ℝ} (h : ∀ x, |ldiff g φ x| ≤ c) : tnorm φ g ≤ c :=
  ciSup_le h
theorem tnorm_nonneg (φ : G → ℝ) (g : G) : 0 ≤ tnorm φ g :=
  Real.iSup_nonneg fun _ => abs_nonneg _
@[simp] theorem tnorm_one (φ : G → ℝ) : tnorm φ 1 = 0 :=
  le_antisymm (tnorm_le fun x => by simp) (tnorm_nonneg φ 1)
theorem tnorm_le_two_mul (hB : ∀ x, |φ x| ≤ B) (g : G) : tnorm φ g ≤ 2 * B :=
  tnorm_le (abs_ldiff_le hB g)
theorem tnorm_mul_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    tnorm φ (g * h) ≤ tnorm φ g + tnorm φ h :=
  tnorm_le fun x => by
    rw [ldiff_mul_apply]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_ldiff_le_tnorm hB g x) (abs_ldiff_le_tnorm hB h _))
theorem tnorm_le_of_nonneg_of_le (h0 : ∀ x, 0 ≤ φ x) (hB : ∀ x, φ x ≤ B) (g : G) :
    tnorm φ g ≤ B :=
  tnorm_le fun x => by
    rw [ldiff_apply, abs_le]
    constructor <;> linarith [h0 x, hB x, h0 (g⁻¹ * x), hB (g⁻¹ * x)]
theorem tnorm_list_prod_le (hB : ∀ x, |φ x| ≤ B) (l : List G) :
    tnorm φ l.prod ≤ (l.map (tnorm φ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (tnorm_mul_le hB a l.prod).trans (add_le_add le_rfl ih)
theorem tnorm_inv (hB : ∀ x, |φ x| ≤ B) (g : G) : tnorm φ g⁻¹ = tnorm φ g := by
  apply le_antisymm
  · exact tnorm_le fun x => by
      rw [ldiff_inv_apply, abs_neg]; exact abs_ldiff_le_tnorm hB g _
  · exact tnorm_le fun x => by
      have := ldiff_inv_apply g⁻¹ φ x
      rw [inv_inv] at this
      rw [this, abs_neg]; exact abs_ldiff_le_tnorm hB g⁻¹ _
theorem tnorm_pow_le (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) :
    tnorm φ (g ^ n) ≤ n * tnorm φ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc tnorm φ (g ^ n * g) ≤ tnorm φ (g ^ n) + tnorm φ g := tnorm_mul_le hB _ _
      _ ≤ n * tnorm φ g + tnorm φ g := by linarith
      _ = (n + 1 : ℕ) * tnorm φ g := by push_cast; ring
theorem abs_ldiff_ldiff_le_tnorm (hB : ∀ x, |φ x| ≤ B) (g k x : G) :
    |ldiff k (ldiff g φ) x| ≤ tnorm (ldiff g φ) k :=
  abs_ldiff_le_tnorm (abs_ldiff_le hB g) k x
theorem tnorm_pow_ge (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) :
    n * tnorm φ g ≤ tnorm φ (g ^ n) + ∑ i ∈ Finset.Ico 1 n, tnorm (ldiff g φ) (g ^ i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← le_div_iff₀' hn']
  refine tnorm_le fun x => ?_
  rw [le_div_iff₀' hn', ← abs_of_pos hn', ← abs_mul]
  have key := ldiff_pow_apply g φ n x
  have : (n : ℝ) * ldiff g φ x
      = ldiff (g ^ n) φ x + ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g φ) x := by
    linarith
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add (abs_ldiff_le_tnorm hB _ x) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_ldiff_ldiff_le_tnorm hB g _ x
theorem tnorm_pow_ge_of_le (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) {c : ℝ}
    (hc : ∀ i ∈ Finset.Ico 1 n, ∀ x, |ldiff (g ^ i) (ldiff g φ) x| ≤ c) :
    n * tnorm φ g ≤ tnorm φ (g ^ n) + ((n - 1 : ℕ) : ℝ) * c := by
  refine (tnorm_pow_ge hB g n).trans (add_le_add le_rfl ?_)
  have := Finset.sum_le_card_nsmul (Finset.Ico 1 n) (fun i => tnorm (ldiff g φ) (g ^ i)) c
    fun i hi => tnorm_le (hc i hi)
  simpa [Nat.card_Ico, nsmul_eq_mul] using this
theorem tnorm_commutator_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    tnorm φ (g⁻¹ * h⁻¹ * g * h) ≤ tnorm (ldiff g φ) h + tnorm (ldiff h φ) g :=
  tnorm_le fun z => by
    have := ldiff_commutator_apply g h φ (h * g * z)
    have e : g⁻¹ * h⁻¹ * (h * g * z) = z := by group
    rw [e] at this
    rw [this]
    exact (abs_sub _ _).trans
      (add_le_add (abs_ldiff_ldiff_le_tnorm hB g h _) (abs_ldiff_ldiff_le_tnorm hB h g _))
theorem abs_tnorm_sub_tnorm_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    |tnorm φ g - tnorm φ h| ≤ tnorm φ (g⁻¹ * h) := by
  have h1 := tnorm_mul_le hB g (g⁻¹ * h)
  have h2 := tnorm_mul_le hB h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : tnorm φ (h⁻¹ * g) = tnorm φ (g⁻¹ * h) := by
    rw [← tnorm_inv hB (g⁻¹ * h), mul_inv_rev, inv_inv]
  rw [abs_le]; constructor <;> linarith
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem continuous_of_tendsto_tnorm (hB : ∀ x, |φ x| ≤ B)
    (h1 : Tendsto (tnorm φ) (𝓝 1) (𝓝 0)) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have ht : Tendsto (fun x => x₀ * x⁻¹) (𝓝 x₀) (𝓝 1) := by
    have := (continuous_const.mul continuous_inv).tendsto x₀ (f := fun x : G => x₀ * x⁻¹)
    simpa using this
  have h2 := h1.comp ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h2
  have := abs_ldiff_le_tnorm hB (x₀ * x⁻¹) x₀
  rw [ldiff_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at this
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact this
theorem tendsto_tnorm_nhds_one (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (tnorm φ) (𝓝 1) (𝓝 0) := by
  set K := tsupport φ
  have key : ∀ ε > 0, ∀ᶠ g in 𝓝 (1 : G), ∀ x, |ldiff g φ x| < ε := by
    intro ε hε
    have P1 : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K, |φ (g⁻¹ * y) - φ y| < ε := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : G × G => |φ (z.1⁻¹ * z.2) - φ z.2| := by fun_prop
      exact (hcont.tendsto (1, y)).eventually_lt_const (by simpa using hε)
    have P2 : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K, |φ (g * y) - φ y| < ε := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : G × G => |φ (z.1 * z.2) - φ z.2| := by fun_prop
      exact (hcont.tendsto (1, y)).eventually_lt_const (by simpa using hε)
    filter_upwards [P1, P2] with g h1 h2 x
    rw [ldiff_apply]
    by_cases hx : x ∈ K
    · rw [abs_sub_comm]; exact h1 x hx
    by_cases hy : g⁻¹ * x ∈ K
    · have := h2 _ hy
      rwa [mul_inv_cancel_left] at this
    rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]
    simpa using hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key (ε / 2) (half_pos hε)] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tnorm_nonneg φ g)]
  exact (tnorm_le fun x => (hg x).le).trans_lt (half_lt_self hε)
end TNorm
section Conv
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} {ψ η : G → ℝ}
noncomputable def conv (μ : Measure G) (ψ η : G → ℝ) (x : G) : ℝ := ∫ y, ψ y * η (y⁻¹ * x) ∂μ
theorem conv_apply (μ : Measure G) (ψ η : G → ℝ) (x : G) :
    conv μ ψ η x = ∫ y, ψ y * η (y⁻¹ * x) ∂μ := rfl
theorem conv_mul_right (μ : Measure G) (ψ η : G → ℝ) (x h : G) :
    conv μ ψ η (x * h) = conv μ ψ (fun z => η (z * h)) x := by
  simp only [conv_apply, mul_assoc]
theorem exists_ne_zero_of_conv_ne_zero {x : G} (h : conv μ ψ η x ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ η (y⁻¹ * x) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  rw [conv_apply]
  have : (fun y => ψ y * η (y⁻¹ * x)) = fun _ => 0 := by
    ext y
    by_cases hy : ψ y = 0
    · simp [hy]
    · simp [hne y hy]
  rw [this, integral_zero]
theorem support_conv_subset : support (conv μ ψ η) ⊆ support ψ * support η := by
  intro x hx
  obtain ⟨y, hy, hy'⟩ := exists_ne_zero_of_conv_ne_zero hx
  exact ⟨y, hy, y⁻¹ * x, hy', mul_inv_cancel_left y x⟩
theorem mem_mul_of_conv_ne_zero {S T : Set G} (hS : support ψ ⊆ S) (hT : support η ⊆ T)
    {x : G} (h : conv μ ψ η x ≠ 0) : x ∈ S * T :=
  mul_subset_mul hS hT (support_conv_subset h)
theorem conv_nonneg (hψ : ∀ y, 0 ≤ ψ y) (hη : ∀ z, 0 ≤ η z) (x : G) : 0 ≤ conv μ ψ η x :=
  integral_nonneg fun y => mul_nonneg (hψ y) (hη _)
theorem abs_conv_le {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞) (hψ : ∀ y ∈ S, |ψ y| ≤ a)
    (hψS : ∀ y ∉ S, ψ y = 0) (hη : ∀ z, |η z| ≤ b) (x : G) :
    |conv μ ψ η x| ≤ a * b * (μ S).toReal := by
  refine abs_integral_le_mul_measure hμS (fun y hy => ?_) (fun y hy => by simp [hψS y hy])
  rw [abs_mul]
  exact mul_le_mul (hψ y hy) (hη _) (abs_nonneg _) ((abs_nonneg _).trans (hψ y hy))
theorem conv_le {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞) (hψ : ∀ y ∈ S, |ψ y| ≤ a)
    (hψS : ∀ y ∉ S, ψ y = 0) (hη : ∀ z, |η z| ≤ b) (x : G) :
    conv μ ψ η x ≤ a * b * (μ S).toReal :=
  (le_abs_self _).trans (abs_conv_le hμS hψ hψS hη x)
theorem abs_conv_le_integral {b : ℝ} (hψ : Integrable ψ μ) (hη : ∀ z, |η z| ≤ b) (x : G) :
    |conv μ ψ η x| ≤ (∫ y, |ψ y| ∂μ) * b := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hψ.abs.mul_const b) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hη _) (abs_nonneg _)
variable [MeasurableMul G]
theorem integrable_ldiff [μ.IsMulLeftInvariant] (hψ : Integrable ψ μ) (g : G) :
    Integrable (ldiff g ψ) μ :=
  hψ.sub (hψ.comp_mul_left g⁻¹)
theorem measurable_ldiff {f : G → ℝ} (hf : Measurable f) (g : G) : Measurable (ldiff g f) :=
  hf.sub (hf.comp (measurable_const_mul g⁻¹))
theorem measure_smul_set [μ.IsMulLeftInvariant] (g : G) (S : Set G) : μ (g • S) = μ S := by
  rw [← Set.preimage_smul_inv, ← measure_preimage_mul μ g⁻¹ S]
  rfl
theorem conv_comp_mul_left [μ.IsMulLeftInvariant] (g x : G) :
    conv μ (fun y => ψ (g * y)) η x = conv μ ψ η (g * x) := by
  rw [conv_apply, conv_apply,
    ← integral_mul_left_eq_self (fun y => ψ y * η (y⁻¹ * (g * x))) g]
  congr 1; ext y
  congr 2; group
variable [MeasurableInv G]
theorem integrable_conv_integrand {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (x : G) : Integrable (fun y => ψ y * η (y⁻¹ * x)) μ :=
  hψ.mul_bdd (hη.comp (measurable_inv.mul_const x)).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hηb _)
theorem le_conv {U : Set G} {b c : ℝ} (hU : MeasurableSet U) (hψ : Integrable ψ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (hψ0 : ∀ y, 0 ≤ ψ y) (hη0 : ∀ z, 0 ≤ η z)
    {x : G} (hc : ∀ y ∈ U, c ≤ ψ y * η (y⁻¹ * x)) : c * (μ U).toReal ≤ conv μ ψ η x := by
  by_cases hμU : μ U = ∞
  · simpa [hμU] using conv_nonneg hψ0 hη0 x
  have hi := integrable_conv_integrand hψ hη hηb x
  calc c * (μ U).toReal ≤ ∫ y in U, ψ y * η (y⁻¹ * x) ∂μ :=
        setIntegral_ge_of_const_le_real hU hμU hc hi.integrableOn
    _ ≤ conv μ ψ η x :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => mul_nonneg (hψ0 y) (hη0 _))
theorem conv_sub_left {b : ℝ} {ψ₁ ψ₂ : G → ℝ} (hψ₁ : Integrable ψ₁ μ) (hψ₂ : Integrable ψ₂ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (x : G) :
    conv μ (ψ₁ - ψ₂) η x = conv μ ψ₁ η x - conv μ ψ₂ η x := by
  simp only [conv_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_conv_integrand hψ₁ hη hηb x)
    (integrable_conv_integrand hψ₂ hη hηb x)
theorem conv_sub_right {b₁ b₂ : ℝ} {η₁ η₂ : G → ℝ} (hψ : Integrable ψ μ)
    (hη₁ : Measurable η₁) (hη₁b : ∀ z, |η₁ z| ≤ b₁) (hη₂ : Measurable η₂)
    (hη₂b : ∀ z, |η₂ z| ≤ b₂) (x : G) :
    conv μ ψ (η₁ - η₂) x = conv μ ψ η₁ x - conv μ ψ η₂ x := by
  simp only [conv_apply, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_conv_integrand hψ hη₁ hη₁b x)
    (integrable_conv_integrand hψ hη₂ hη₂b x)
theorem ldiff_conv [μ.IsMulLeftInvariant] {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (g : G) : ldiff g (conv μ ψ η) = conv μ (ldiff g ψ) η := by
  ext x
  have h := conv_sub_left hψ (hψ.comp_mul_left g⁻¹) hη hηb x
  rw [conv_comp_mul_left] at h
  rw [ldiff_apply, ← h]
  rfl
theorem ldiff_ldiff_conv [μ.IsMulLeftInvariant] {b : ℝ} (hψ : Integrable ψ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (g k x : G) :
    ldiff k (ldiff g (conv μ ψ η)) x
      = ∫ y, ldiff g ψ y * ldiff (y⁻¹ * k * y) η (y⁻¹ * x) ∂μ := by
  rw [ldiff_conv hψ hη hηb g, ldiff_apply, conv_apply, conv_apply,
    ← integral_sub (integrable_conv_integrand (integrable_ldiff hψ g) hη hηb x)
      (integrable_conv_integrand (integrable_ldiff hψ g) hη hηb (k⁻¹ * x))]
  congr 1; ext y
  have e : (y⁻¹ * k * y)⁻¹ * (y⁻¹ * x) = y⁻¹ * (k⁻¹ * x) := by group
  simp only [ldiff_apply]
  rw [e, mul_sub]
theorem tnorm_conv_le [μ.IsMulLeftInvariant] {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞)
    (hψ : Measurable ψ) (hψb : ∀ y, |ψ y| ≤ a) (hψS : ∀ y ∉ S, ψ y = 0)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (g : G) :
    tnorm (conv μ ψ η) g ≤ 2 * (μ S).toReal * b * tnorm ψ g := by
  have hψi : Integrable ψ μ := integrable_of_bdd_of_notMem_eq_zero hψ hψb hμS hψS
  set S' : Set G := S ∪ (fun y => g⁻¹ * y) ⁻¹' S
  have hS'le : μ S' ≤ μ S + μ S :=
    (measure_union_le _ _).trans (by rw [measure_preimage_mul])
  have hμS' : μ S' ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμS, hμS⟩) hS'le
  have hS'real : (μ S').toReal ≤ 2 * (μ S).toReal := by
    rw [two_mul, ← ENNReal.toReal_add hμS hμS]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμS, hμS⟩) hS'le
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hηb 1)
  refine tnorm_le fun x => ?_
  rw [ldiff_conv hψi hη hηb g]
  refine (abs_conv_le hμS' (fun y _ => abs_ldiff_le_tnorm hψb g y) (fun y hy => ?_) hηb x).trans ?_
  · simp only [S', mem_union, mem_preimage, not_or] at hy
    simp [hψS _ hy.1, hψS _ hy.2]
  · have := mul_le_mul_of_nonneg_left hS'real (mul_nonneg (tnorm_nonneg ψ g) hb0)
    linarith
theorem abs_conv_mul_right_sub_le {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (x h : G) :
    |conv μ ψ η (x * h) - conv μ ψ η x|
      ≤ (∫ y, |ψ y| ∂μ) * tnorm (fun z => η z⁻¹) h := by
  have hη' : ∀ z, |(fun z => η z⁻¹) z| ≤ b := fun z => hηb _
  rw [conv_mul_right, ← conv_sub_right (η₁ := fun z => η (z * h)) hψ
    (hη.comp (measurable_mul_const h)) (fun z => hηb _) hη hηb x]
  refine abs_conv_le_integral hψ (fun z => ?_) x
  have := abs_ldiff_le_tnorm hη' h z⁻¹
  simp only [ldiff_apply, inv_inv, mul_inv_rev] at this
  rw [Pi.sub_apply, abs_sub_comm]
  exact this
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
theorem tendsto_tnorm_conv [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {b : ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) : Tendsto (tnorm (conv μ ψ η)) (𝓝 1) (𝓝 0) := by
  obtain ⟨a, ha⟩ := hψc.exists_bound_of_continuous hψ
  have hμS : μ (tsupport ψ) ≠ ∞ := hψc.measure_lt_top.ne
  have h0 : ∀ y ∉ tsupport ψ, ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hle := tnorm_conv_le (μ := μ) hμS hψ.measurable (fun y => ha y) h0 hη hηb
  have ht := (tendsto_tnorm_nhds_one hψ hψc).const_mul (2 * (μ (tsupport ψ)).toReal * b)
  rw [mul_zero] at ht
  exact squeeze_zero (fun g => tnorm_nonneg _ g) hle ht
end Conv
end HSFormal.GY
end
section
noncomputable section
namespace HSFormal.GY
open MeasureTheory Filter Topology Set
open scoped Pointwise ENNReal
namespace GleasonAux
section ListAux
variable {G : Type*}
theorem sum_map_nonneg {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) (l : List G) : 0 ≤ (l.map ν).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hν a
theorem le_sum_map_of_mem {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) {l : List G} {a : G} (ha : a ∈ l) :
    ν a ≤ (l.map ν).sum :=
  List.single_le_sum (fun x hx => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hν b) _
    (List.mem_map_of_mem ha)
theorem length_mul_le_sum_map {ν : G → ℝ} {c : ℝ} (hν : ∀ g, c ≤ ν g) (l : List G) :
    (l.length : ℝ) * c ≤ (l.map ν).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith [hν a]
theorem sum_map_add_const (ν : G → ℝ) (ε : ℝ) (l : List G) :
    (l.map fun g => ν g + ε).sum = (l.map ν).sum + l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring
theorem exists_nhds_list_prod_mem [Monoid G] [TopologicalSpace G] [ContinuousMul G] (L : ℕ)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ W ∈ 𝓝 (1 : G), ∀ l : List G, (∀ h ∈ l, h ∈ W) → l.length ≤ L → l.prod ∈ V := by
  induction L generalizing V with
  | zero =>
    refine ⟨V, hV, fun l _ hl => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), List.prod_nil]
    exact mem_of_mem_nhds hV
  | succ L ih =>
    obtain ⟨V', hV'o, hV'1, hV'⟩ := exists_open_nhds_one_mul_subset hV
    obtain ⟨W, hW, hWl⟩ := ih (hV'o.mem_nhds hV'1)
    refine ⟨W ∩ V', inter_mem hW (hV'o.mem_nhds hV'1), fun l hl hlen => ?_⟩
    cases l with
    | nil => simpa using mem_of_mem_nhds hV
    | cons a l =>
      rw [List.prod_cons]
      apply hV'
      refine Set.mul_mem_mul (hl a (List.mem_cons.2 (Or.inl rfl))).2 ?_
      refine hWl l (fun h hh => (hl h (List.mem_cons.2 (Or.inr hh))).1) ?_
      simpa using hlen
end ListAux
section Bump
variable {G : Type*} [Group G]
def chainDist (ν : G → ℝ) (U : Set G) (x : G) : ℝ :=
  ⨅ l : {l : List G // l.prod⁻¹ * x ∈ U}, (l.1.map ν).sum
def bump (M : ℝ) (ν : G → ℝ) (U : Set G) (x : G) : ℝ := max (1 - M * chainDist ν U x) 0
variable {ν : G → ℝ} {U : Set G} {M : ℝ}
theorem chainDist_nonneg (hν : ∀ g, 0 ≤ ν g) (x : G) : 0 ≤ chainDist ν U x :=
  Real.iInf_nonneg fun l => sum_map_nonneg hν l.1
theorem bddBelow_chainDist (hν : ∀ g, 0 ≤ ν g) (x : G) :
    BddBelow (range fun l : {l : List G // l.prod⁻¹ * x ∈ U} => (l.1.map ν).sum) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact sum_map_nonneg hν l.1⟩
theorem chainDist_le (hν : ∀ g, 0 ≤ ν g) {x : G} (l : List G) (hl : l.prod⁻¹ * x ∈ U) :
    chainDist ν U x ≤ (l.map ν).sum :=
  ciInf_le (bddBelow_chainDist hν x) ⟨l, hl⟩
theorem chainDist_eq_zero (hν : ∀ g, 0 ≤ ν g) {x : G} (hx : x ∈ U) : chainDist ν U x = 0 :=
  le_antisymm (by simpa using chainDist_le hν (U := U) [] (by simpa using hx))
    (chainDist_nonneg hν x)
theorem nonempty_chain (h1 : (1 : G) ∈ U) (x : G) :
    Nonempty {l : List G // l.prod⁻¹ * x ∈ U} :=
  ⟨⟨[x], by simpa using h1⟩⟩
theorem chainDist_lt_iff (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) {x : G} {c : ℝ} :
    chainDist ν U x < c ↔ ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ (l.map ν).sum < c := by
  have := nonempty_chain h1 x
  rw [chainDist, ciInf_lt_iff (bddBelow_chainDist hν x)]
  constructor
  · rintro ⟨l, hl⟩; exact ⟨l.1, l.2, hl⟩
  · rintro ⟨l, hl, hc⟩; exact ⟨⟨l, hl⟩, hc⟩
theorem chainDist_mul_le (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (h x : G) :
    chainDist ν U (h * x) ≤ ν h + chainDist ν U x := by
  have := nonempty_chain h1 x
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun l => ?_
  rw [sub_le_iff_le_add']
  have hmem : (h :: l.1).prod⁻¹ * (h * x) ∈ U := by
    simpa [List.prod_cons, mul_inv_rev, mul_assoc] using l.2
  simpa using chainDist_le hν (h :: l.1) hmem
theorem abs_chainDist_sub_le (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g)
    (h1 : (1 : G) ∈ U) (g x : G) :
    |chainDist ν U x - chainDist ν U (g⁻¹ * x)| ≤ ν g := by
  have a := chainDist_mul_le hν h1 g⁻¹ x
  have b := chainDist_mul_le hν h1 g (g⁻¹ * x)
  rw [mul_inv_cancel_left] at b
  rw [hsymm] at a
  rw [abs_le]; constructor <;> linarith
theorem bump_nonneg (x : G) : 0 ≤ bump M ν U x := le_max_right _ _
theorem bump_le_one (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (x : G) : bump M ν U x ≤ 1 :=
  max_le (by nlinarith [chainDist_nonneg hν (U := U) x]) zero_le_one
theorem abs_bump_le (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (x : G) : |bump M ν U x| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one hM hν x
theorem bump_eq_one (hν : ∀ g, 0 ≤ ν g) {x : G} (hx : x ∈ U) : bump M ν U x = 1 := by
  simp [bump, chainDist_eq_zero hν hx]
theorem abs_ldiff_bump_le (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g)
    (h1 : (1 : G) ∈ U) (g x : G) : |ldiff g (bump M ν U) x| ≤ M * ν g := by
  rw [ldiff_apply, bump, bump]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - M * chainDist ν U x - (1 - M * chainDist ν U (g⁻¹ * x))
      = -(M * (chainDist ν U x - chainDist ν U (g⁻¹ * x))) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (abs_chainDist_sub_le hν hsymm h1 g x) hM
theorem exists_of_bump_ne_zero (hM : 0 < M) (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) {x : G}
    (hx : bump M ν U x ≠ 0) : ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ M * (l.map ν).sum < 1 := by
  have h : M * chainDist ν U x < 1 := by
    by_contra h
    push Not at h
    exact hx (max_eq_right (by linarith))
  have h' : chainDist ν U x < 1 / M := by rw [lt_div_iff₀ hM]; linarith
  obtain ⟨l, hl, hs⟩ := (chainDist_lt_iff hν h1).1 h'
  exact ⟨l, hl, by rw [lt_div_iff₀ hM] at hs; linarith⟩
variable [TopologicalSpace G] [ContinuousMul G]
theorem isOpen_setOf_chainDist_lt (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (hU : IsOpen U)
    (c : ℝ) : IsOpen {x | chainDist ν U x < c} := by
  have : {x | chainDist ν U x < c}
      = ⋃ l ∈ {l : List G | (l.map ν).sum < c}, (fun x => l.prod⁻¹ * x) ⁻¹' U := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop,
      chainDist_lt_iff hν h1]
    exact ⟨fun ⟨l, h, h'⟩ => ⟨l, h', h⟩, fun ⟨l, h, h'⟩ => ⟨l, h', h⟩⟩
  rw [this]
  exact isOpen_biUnion fun l _ => hU.preimage (continuous_const_mul _)
theorem measurable_bump [MeasurableSpace G] [OpensMeasurableSpace G] (hM : 0 < M)
    (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (hU : IsOpen U) : Measurable (bump M ν U) := by
  refine measurable_of_Ioi fun t => IsOpen.measurableSet ?_
  rcases lt_or_ge t 0 with ht | ht
  · convert isOpen_univ
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact ht.trans_le (bump_nonneg x)
  · have : bump M ν U ⁻¹' Set.Ioi t = {x | chainDist ν U x < (1 - t) / M} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, bump, lt_max_iff,
        lt_div_iff₀ hM]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; left; linarith
    rw [this]
    exact isOpen_setOf_chainDist_lt hν h1 hU _
end Bump
end GleasonAux
open GleasonAux
structure GleasonData (G : Type*) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) where
  B : NSSBase G
  U₀ : Set G
  U₁ : Set G
  U₂ : Set G
  L : ℕ
  m₄ : ℝ
  c₂ : ℝ
  isOpen_U₀ : IsOpen U₀
  one_mem_U₀ : (1 : G) ∈ U₀
  inv_U₀ : U₀⁻¹ = U₀
  S₄_sub : U₀ * U₀ * (U₀ * U₀) ⊆ B.Ub
  L_pos : 0 < L
  inv_U₁ : U₁⁻¹ = U₁
  prod_mem : ∀ l : List G, (∀ h ∈ l, h ∈ U₁) → l.length ≤ L → l.prod ∈ U₀
  U₂_sub : U₂ ⊆ U₀
  conj_mem : ∀ k ∈ U₂, ∀ y ∈ U₀ * (U₀ * U₀), y⁻¹ * k * y ∈ U₁
  m₄_nonneg : 0 ≤ m₄
  escNorm_le_m₄ : ∀ g, escNorm U₀ g ≤ m₄ * escNorm (U₀ * U₀ * (U₀ * U₀)) g
  c₂_nonneg : 0 ≤ c₂
  escNorm_le_c₂ : ∀ g, escNorm U₂ g ≤ c₂ * escNorm U₀ g
  L_large : m₄ / (μ U₀).toReal * (μ (U₀ * (U₀ * U₀))).toReal / L ≤ 1 / 2
namespace GleasonData
section Defs
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  (D : GleasonData G μ)
def ν (ε : ℝ) (g : G) : ℝ := escNorm D.U₀ g + ε
open Classical in
def ν₁ (g : G) : ℝ := if g ∈ D.U₁ then (D.L : ℝ)⁻¹ else 1
def ψ (M ε : ℝ) : G → ℝ := bump M (D.ν ε) D.U₀
def η : G → ℝ := bump 1 D.ν₁ D.U₀
def φ (M ε : ℝ) : G → ℝ := conv μ (D.ψ M ε) D.η
def a₀ : ℝ := (μ D.U₀).toReal
def b₃ : ℝ := (μ (D.U₀ * (D.U₀ * D.U₀))).toReal
def B₀ : ℝ := (μ (D.U₀ * D.U₀)).toReal
def Bc : ℝ := D.m₄ / D.a₀ * D.B₀ * D.c₂
def H13 (M ε : ℝ) : Prop := ∀ l : List G, escNorm D.U₀ l.prod ≤ M * (l.map (D.ν ε)).sum
theorem a₀_nonneg : 0 ≤ D.a₀ := ENNReal.toReal_nonneg
theorem b₃_nonneg : 0 ≤ D.b₃ := ENNReal.toReal_nonneg
theorem B₀_nonneg : 0 ≤ D.B₀ := ENNReal.toReal_nonneg
theorem Bc_nonneg : 0 ≤ D.Bc := by
  have := D.m₄_nonneg; have := D.a₀_nonneg; have := D.B₀_nonneg; have := D.c₂_nonneg
  unfold Bc; positivity
theorem L_large' : D.m₄ / D.a₀ * D.b₃ / D.L ≤ 1 / 2 := D.L_large
theorem one_mem_S₂ : (1 : G) ∈ D.U₀ * D.U₀ := ⟨1, D.one_mem_U₀, 1, D.one_mem_U₀, one_mul 1⟩
theorem S₂_sub_S₃ : D.U₀ * D.U₀ ⊆ D.U₀ * (D.U₀ * D.U₀) :=
  fun y hy => ⟨1, D.one_mem_U₀, y, hy, one_mul y⟩
theorem U₀_sub_S₂ : D.U₀ ⊆ D.U₀ * D.U₀ := fun y hy => ⟨1, D.one_mem_U₀, y, hy, one_mul y⟩
theorem S₃_sub_S₄ : D.U₀ * (D.U₀ * D.U₀) ⊆ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  Set.mul_subset_mul D.U₀_sub_S₂ subset_rfl
theorem S₂_sub_S₄ : D.U₀ * D.U₀ ⊆ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  D.S₂_sub_S₃.trans D.S₃_sub_S₄
theorem U₀_sub_Ub : D.U₀ ⊆ D.B.Ub := (D.U₀_sub_S₂.trans D.S₂_sub_S₄).trans D.S₄_sub
theorem ν_nonneg {ε : ℝ} (hε : 0 ≤ ε) (g : G) : 0 ≤ D.ν ε g :=
  add_nonneg (escNorm_nonneg _ _) hε
theorem ν_inv (ε : ℝ) (g : G) : D.ν ε g⁻¹ = D.ν ε g := by
  simp only [ν, escNorm_inv D.inv_U₀]
theorem escNorm_le_ν {ε : ℝ} (hε : 0 ≤ ε) (g : G) : escNorm D.U₀ g ≤ D.ν ε g :=
  le_add_of_nonneg_right hε
theorem L_pos' : (0 : ℝ) < D.L := by exact_mod_cast D.L_pos
theorem ν₁_nonneg (g : G) : 0 ≤ D.ν₁ g := by
  unfold ν₁; split_ifs
  · exact inv_nonneg.2 D.L_pos'.le
  · exact zero_le_one
theorem inv_L_le_ν₁ (g : G) : (D.L : ℝ)⁻¹ ≤ D.ν₁ g := by
  unfold ν₁; split_ifs
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast D.L_pos)
theorem ν₁_of_mem {g : G} (hg : g ∈ D.U₁) : D.ν₁ g = (D.L : ℝ)⁻¹ := by simp [ν₁, hg]
theorem ν₁_of_notMem {g : G} (hg : g ∉ D.U₁) : D.ν₁ g = 1 := by simp [ν₁, hg]
theorem ν₁_inv (g : G) : D.ν₁ g⁻¹ = D.ν₁ g := by
  have : g⁻¹ ∈ D.U₁ ↔ g ∈ D.U₁ := by
    rw [← Set.mem_inv, D.inv_U₁]
  by_cases hg : g ∈ D.U₁
  · rw [D.ν₁_of_mem hg, D.ν₁_of_mem (this.2 hg)]
  · rw [D.ν₁_of_notMem hg, D.ν₁_of_notMem (fun h => hg (this.1 h))]
theorem H13_mono {M M' ε : ℝ} (h : D.H13 M ε) (hMM : M ≤ M') (hε : 0 ≤ ε) : D.H13 M' ε :=
  fun l => (h l).trans (mul_le_mul_of_nonneg_right hMM (sum_map_nonneg (D.ν_nonneg hε) l))
theorem H13_init {ε : ℝ} (hε : 0 < ε) : D.H13 ε⁻¹ ε := by
  intro l
  cases l with
  | nil => simp [escNorm_one D.one_mem_U₀]
  | cons a l =>
    have h1 : ε ≤ ((a :: l).map (D.ν ε)).sum := by
      have := le_sum_map_of_mem (D.ν_nonneg hε.le) (List.mem_cons.2 (Or.inl rfl) : a ∈ a :: l)
      have h3 : ε ≤ D.ν ε a := le_add_of_nonneg_left (escNorm_nonneg _ _)
      linarith
    calc escNorm D.U₀ (a :: l).prod ≤ 1 := escNorm_le_one _ _
      _ = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ ε⁻¹ * ((a :: l).map (D.ν ε)).sum := by gcongr
theorem mem_S₂_of_ψ_ne_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : D.ψ M ε x ≠ 0) : x ∈ D.U₀ * D.U₀ := by
  obtain ⟨l, hl, hs⟩ := exists_of_bump_ne_zero hM (D.ν_nonneg hε) D.one_mem_U₀ hx
  have hp := mem_of_escNorm_lt_one ((h13 l).trans_lt hs)
  have e : x = l.prod * (l.prod⁻¹ * x) := by group
  rw [e]
  exact Set.mul_mem_mul hp hl
theorem mem_S₂_of_η_ne_zero {x : G} (hx : D.η x ≠ 0) : x ∈ D.U₀ * D.U₀ := by
  obtain ⟨l, hl, hs⟩ := exists_of_bump_ne_zero one_pos D.ν₁_nonneg D.one_mem_U₀ hx
  rw [one_mul] at hs
  have hall : ∀ h ∈ l, h ∈ D.U₁ := by
    intro h hh
    by_contra hn
    have := le_sum_map_of_mem D.ν₁_nonneg hh
    rw [D.ν₁_of_notMem hn] at this
    linarith
  have hlen : l.length ≤ D.L := by
    have h1 := length_mul_le_sum_map D.inv_L_le_ν₁ l
    have h2 : (l.length : ℝ) * (D.L : ℝ)⁻¹ < 1 := h1.trans_lt hs
    rw [← div_eq_mul_inv, div_lt_one D.L_pos'] at h2
    exact_mod_cast h2.le
  have hp := D.prod_mem l hall hlen
  have e : x = l.prod * (l.prod⁻¹ * x) := by group
  rw [e]
  exact Set.mul_mem_mul hp hl
theorem ψ_eq_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : x ∉ D.U₀ * D.U₀) : D.ψ M ε x = 0 := by
  by_contra h; exact hx (D.mem_S₂_of_ψ_ne_zero hM hε h13 h)
theorem η_eq_zero {x : G} (hx : x ∉ D.U₀ * D.U₀) : D.η x = 0 := by
  by_contra h; exact hx (D.mem_S₂_of_η_ne_zero h)
theorem ψ_nonneg (M ε : ℝ) (x : G) : 0 ≤ D.ψ M ε x := bump_nonneg x
theorem η_nonneg (x : G) : 0 ≤ D.η x := bump_nonneg x
theorem abs_ψ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (x : G) : |D.ψ M ε x| ≤ 1 :=
  abs_bump_le hM (D.ν_nonneg hε) x
theorem abs_η_le (x : G) : |D.η x| ≤ 1 := abs_bump_le zero_le_one D.ν₁_nonneg x
theorem ψ_eq_one (M : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x : G} (hx : x ∈ D.U₀) : D.ψ M ε x = 1 :=
  bump_eq_one (D.ν_nonneg hε) hx
theorem η_eq_one {x : G} (hx : x ∈ D.U₀) : D.η x = 1 := bump_eq_one D.ν₁_nonneg hx
theorem abs_ldiff_ψ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (g x : G) :
    |ldiff g (D.ψ M ε) x| ≤ M * D.ν ε g :=
  abs_ldiff_bump_le hM (D.ν_nonneg hε) (D.ν_inv ε) D.one_mem_U₀ g x
theorem abs_ldiff_η_le {k : G} (hk : k ∈ D.U₁) (x : G) : |ldiff k D.η x| ≤ (D.L : ℝ)⁻¹ := by
  have := abs_ldiff_bump_le zero_le_one D.ν₁_nonneg D.ν₁_inv D.one_mem_U₀ k x
  rwa [one_mul, D.ν₁_of_mem hk] at this
end Defs
section Conv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] (D : GleasonData G μ)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_ne_top {S : Set G} (hS : S ⊆ D.B.Ub) : μ S ≠ ∞ :=
  ((measure_mono (hS.trans subset_closure)).trans_lt
    D.B.isCompact_closure.measure_lt_top).ne
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem a₀_pos : 0 < D.a₀ :=
  ENNReal.toReal_pos (D.isOpen_U₀.measure_pos μ ⟨1, D.one_mem_U₀⟩).ne'
    (D.measure_ne_top D.U₀_sub_Ub)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_S₂_ne_top : μ (D.U₀ * D.U₀) ≠ ∞ := D.measure_ne_top (D.S₂_sub_S₄.trans D.S₄_sub)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_S₃_ne_top : μ (D.U₀ * (D.U₀ * D.U₀)) ≠ ∞ :=
  D.measure_ne_top (D.S₃_sub_S₄.trans D.S₄_sub)
omit [μ.IsHaarMeasure] in
theorem measurable_ψ {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) : Measurable (D.ψ M ε) :=
  measurable_bump hM (D.ν_nonneg hε) D.one_mem_U₀ D.isOpen_U₀
omit [μ.IsHaarMeasure] in
theorem measurable_η : Measurable D.η :=
  measurable_bump one_pos D.ν₁_nonneg D.one_mem_U₀ D.isOpen_U₀
theorem integrable_ψ {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    Integrable (D.ψ M ε) μ :=
  integrable_of_bdd_of_notMem_eq_zero (D.measurable_ψ hM hε) (D.abs_ψ_le hM.le hε)
    D.measure_S₂_ne_top fun _ hy => D.ψ_eq_zero hM hε h13 hy
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem φ_nonneg (M ε : ℝ) (x : G) : 0 ≤ D.φ M ε x :=
  conv_nonneg (D.ψ_nonneg M ε) D.η_nonneg x
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem abs_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (x : G) :
    |D.φ M ε x| ≤ D.B₀ := by
  have := abs_conv_le (μ := μ) (S := D.U₀ * D.U₀) D.measure_S₂_ne_top
    (fun y _ => D.abs_ψ_le hM.le hε y) (fun _ hy => D.ψ_eq_zero hM hε h13 hy) D.abs_η_le x
  rw [one_mul, one_mul] at this
  exact this
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem mem_S₄_of_φ_ne_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : D.φ M ε x ≠ 0) : x ∈ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  mem_mul_of_conv_ne_zero (fun _ hy => D.mem_S₂_of_ψ_ne_zero hM hε h13 hy)
    (fun _ hy => D.mem_S₂_of_η_ne_zero hy) hx
theorem a₀_le_φ_one {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    D.a₀ ≤ D.φ M ε 1 := by
  have := le_conv (μ := μ) (U := D.U₀) (c := 1) D.isOpen_U₀.measurableSet
    (D.integrable_ψ hM hε h13) D.measurable_η D.abs_η_le (D.ψ_nonneg M ε) D.η_nonneg
    (x := 1) fun y hy => by
      have hy' : y⁻¹ ∈ D.U₀ := by rw [← Set.mem_inv, D.inv_U₀]; exact hy
      rw [D.ψ_eq_one M hε hy, mul_one, D.η_eq_one hy', mul_one]
  rw [one_mul] at this
  exact this
theorem escNorm_le_tnorm {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (g : G) :
    escNorm D.U₀ g ≤ D.m₄ / D.a₀ * tnorm (D.φ M ε) g := by
  have hB := D.abs_φ_le hM hε h13
  have ha₀ := D.a₀_pos
  have hs := tnorm_nonneg (D.φ M ε) g
  have key : escNorm (D.U₀ * D.U₀ * (D.U₀ * D.U₀)) g ≤ tnorm (D.φ M ε) g / D.a₀ := by
    rw [escNorm_le_iff (div_nonneg hs ha₀.le)]
    intro i hi hic
    have his : (i : ℝ) * tnorm (D.φ M ε) g < D.a₀ := by
      rw [mul_div_assoc', div_lt_one ha₀] at hic; exact hic
    have h1 : |ldiff (g⁻¹ ^ i) (D.φ M ε) 1| ≤ tnorm (D.φ M ε) (g⁻¹ ^ i) :=
      abs_ldiff_le_tnorm hB _ 1
    have h2 : tnorm (D.φ M ε) (g⁻¹ ^ i) ≤ i * tnorm (D.φ M ε) g⁻¹ := tnorm_pow_le hB _ _
    rw [tnorm_inv hB] at h2
    have h3 : ldiff (g⁻¹ ^ i) (D.φ M ε) 1 = D.φ M ε 1 - D.φ M ε (g ^ i) := by
      simp [ldiff_apply, inv_pow]
    have h4 := D.a₀_le_φ_one hM hε h13
    refine D.mem_S₄_of_φ_ne_zero hM hε h13 fun h0 => ?_
    rw [h3, h0, sub_zero, abs_of_nonneg (D.φ_nonneg M ε 1)] at h1
    linarith
  calc escNorm D.U₀ g ≤ D.m₄ * escNorm (D.U₀ * D.U₀ * (D.U₀ * D.U₀)) g := D.escNorm_le_m₄ g
    _ ≤ D.m₄ * (tnorm (D.φ M ε) g / D.a₀) := by gcongr; exact D.m₄_nonneg
    _ = D.m₄ / D.a₀ * tnorm (D.φ M ε) g := by ring
theorem abs_ldiff_ldiff_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {g k : G}
    (hg : g ∈ D.U₀) (hk : k ∈ D.U₂) (x : G) :
    |ldiff k (ldiff g (D.φ M ε)) x| ≤ M * D.ν ε g * (D.L : ℝ)⁻¹ * D.b₃ := by
  have hψi := D.integrable_ψ hM hε h13
  rw [φ, ldiff_ldiff_conv hψi D.measurable_η D.abs_η_le g k x]
  refine abs_integral_le_mul_measure (S := D.U₀ * (D.U₀ * D.U₀)) D.measure_S₃_ne_top
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [abs_mul]
    have := D.ν_nonneg hε g
    exact mul_le_mul (D.abs_ldiff_ψ_le hM.le hε g y) (D.abs_ldiff_η_le (D.conj_mem k hk y hy) _)
      (abs_nonneg _) (by positivity)
  · have h1 : D.ψ M ε y = 0 := D.ψ_eq_zero hM hε h13 fun h => hy (D.S₂_sub_S₃ h)
    have h2 : D.ψ M ε (g⁻¹ * y) = 0 := D.ψ_eq_zero hM hε h13 fun h =>
      hy ⟨g, hg, g⁻¹ * y, h, mul_inv_cancel_left g y⟩
    rw [ldiff_apply, h1, h2, sub_zero, zero_mul]
theorem tnorm_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (g : G) :
    tnorm (D.φ M ε) g ≤ (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g := by
  have hB := D.abs_φ_le hM hε h13
  set c := M * D.ν ε g * (D.L : ℝ)⁻¹ * D.b₃ with hc
  have hc0 : 0 ≤ c := by
    have := D.ν_nonneg hε g; have := D.b₃_nonneg; have := D.L_pos'
    positivity
  have step : tnorm (D.φ M ε) g ≤ D.B₀ * escNorm D.U₂ g + c := by
    refine le_mul_escNorm_add D.B₀_nonneg fun n hn hpow => ?_
    have h := tnorm_pow_ge_of_le hB g n (c := c) fun i hi x => by
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.1 hi
      have hg1 : g ∈ D.U₂ := by simpa using hpow 1 le_rfl (lt_of_le_of_lt hi1 hin)
      exact D.abs_ldiff_ldiff_φ_le hM hε h13 (D.U₂_sub hg1) (hpow i hi1 hin) x
    have hgn : tnorm (D.φ M ε) (g ^ n) ≤ D.B₀ :=
      tnorm_le_of_nonneg_of_le (D.φ_nonneg M ε) (fun x => (le_abs_self _).trans (hB x)) _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hcn := mul_le_mul_of_nonneg_right hcast hc0
    rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0]
    linarith
  have h2 := D.escNorm_le_c₂ g
  have h3 := D.escNorm_le_ν hε g
  have hB₀ := D.B₀_nonneg
  have hc₂ := D.c₂_nonneg
  calc tnorm (D.φ M ε) g ≤ D.B₀ * escNorm D.U₂ g + c := step
    _ ≤ D.B₀ * (D.c₂ * D.ν ε g) + c := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hc₂)
    _ = (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g := by rw [hc]; ring
theorem bootstrap {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    D.H13 (D.Bc + M / 2) ε := by
  intro l
  have hB := D.abs_φ_le hM hε h13
  have hK : 0 ≤ D.m₄ / D.a₀ := div_nonneg D.m₄_nonneg D.a₀_nonneg
  have hS := sum_map_nonneg (D.ν_nonneg hε) l
  have hcoef : D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L) ≤ D.Bc + M / 2 := by
    have e : D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L)
        = D.Bc + M * (D.m₄ / D.a₀ * D.b₃ / D.L) := by unfold Bc; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left D.L_large' hM.le
    linarith
  calc escNorm D.U₀ l.prod ≤ D.m₄ / D.a₀ * tnorm (D.φ M ε) l.prod :=
        D.escNorm_le_tnorm hM hε h13 _
    _ ≤ D.m₄ / D.a₀ * (l.map (tnorm (D.φ M ε))).sum := by
        gcongr; exact tnorm_list_prod_le hB l
    _ ≤ D.m₄ / D.a₀ * (l.map fun g => (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g).sum := by
        gcongr; exact List.sum_le_sum fun g _ => D.tnorm_φ_le hM hε h13 g
    _ = D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L) * (l.map (D.ν ε)).sum := by
        rw [List.sum_map_mul_left]; ring
    _ ≤ (D.Bc + M / 2) * (l.map (D.ν ε)).sum := by gcongr
theorem H13_iter {ε : ℝ} (hε : 0 < ε) (k : ℕ) : D.H13 (2 * D.Bc + ε⁻¹ / 2 ^ k) ε := by
  induction k with
  | zero =>
    refine D.H13_mono (D.H13_init hε) ?_ hε.le
    simp only [pow_zero, div_one]
    linarith [D.Bc_nonneg]
  | succ k ih =>
    have hM : 0 < 2 * D.Bc + ε⁻¹ / 2 ^ k := by have := D.Bc_nonneg; positivity
    have h := D.bootstrap hM hε.le ih
    have e : D.Bc + (2 * D.Bc + ε⁻¹ / 2 ^ k) / 2 = 2 * D.Bc + ε⁻¹ / 2 ^ (k + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e] at h
    exact h
theorem H13_final {ε : ℝ} (hε : 0 < ε) : D.H13 (2 * D.Bc + 1) ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ε⁻¹ (one_lt_two : (1 : ℝ) < 2)
  refine D.H13_mono (D.H13_iter hε k) ?_ hε.le
  have : ε⁻¹ / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hk.le
  linarith
theorem escNorm_prod_le (l : List G) :
    escNorm D.U₀ l.prod ≤ (2 * D.Bc + 1) * (l.map (escNorm D.U₀)).sum := by
  set K := 2 * D.Bc + 1 with hK
  have hK1 : 1 ≤ K := by linarith [D.Bc_nonneg]
  have hS := sum_map_nonneg (escNorm_nonneg D.U₀) l
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlen : (0 : ℝ) < l.length + 1 := by positivity
  set ε := δ / (K * (l.length + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have h := D.H13_final hε0 l
  have e : (l.map (D.ν ε)).sum = (l.map (escNorm D.U₀)).sum + l.length * ε :=
    sum_map_add_const (escNorm D.U₀) ε l
  rw [e] at h
  have h2 : K * (l.length * ε) ≤ δ := by
    rw [hε]
    have hKpos : 0 < K := by linarith
    rw [show K * (l.length * (δ / (K * (l.length + 1)))) = δ * (l.length / (l.length + 1)) by
      field_simp]
    have : (l.length : ℝ) / (l.length + 1) ≤ 1 := by
      rw [div_le_one hlen]; linarith
    nlinarith
  nlinarith
end Conv
end GleasonData
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem NSSBase.exists_gleasonData [MeasurableSpace G] [BorelSpace G] (B : NSSBase G)
    (μ : Measure G) [μ.IsHaarMeasure] : ∃ D : GleasonData G μ, D.B = B := by
  obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset B.mem_nhds
  obtain ⟨V₂, hV₂o, hV₂1, hV₂⟩ := exists_open_nhds_one_mul_subset (hV₁o.mem_nhds hV₁1)
  set U₀ : Set G := V₂ ∩ V₂⁻¹ with hU₀
  have hU₀o : IsOpen U₀ := hV₂o.inter hV₂o.inv
  have h1 : (1 : G) ∈ U₀ := ⟨hV₂1, by simpa using hV₂1⟩
  have hinv : U₀⁻¹ = U₀ := by rw [hU₀, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₀V₂ : U₀ ⊆ V₂ := Set.inter_subset_left
  have hS₂ : U₀ * U₀ ⊆ V₁ := (Set.mul_subset_mul hU₀V₂ hU₀V₂).trans hV₂
  have hS₄ : U₀ * U₀ * (U₀ * U₀) ⊆ B.Ub := (Set.mul_subset_mul hS₂ hS₂).trans hV₁
  have hU₀S₂ : U₀ ⊆ U₀ * U₀ := fun y hy => ⟨1, h1, y, hy, one_mul y⟩
  have h1S₂ : (1 : G) ∈ U₀ * U₀ := ⟨1, h1, 1, h1, one_mul 1⟩
  have hS₂S₄ : U₀ * U₀ ⊆ U₀ * U₀ * (U₀ * U₀) := fun y hy => ⟨1, h1S₂, y, hy, one_mul y⟩
  have hU₀Ub : U₀ ⊆ B.Ub := (hU₀S₂.trans hS₂S₄).trans hS₄
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds h1
  obtain ⟨m₄, hm₄1, hm₄⟩ := B.escNorm_le hS₄ hU₀n
  set a₀ := (μ U₀).toReal with ha₀
  set b₃ := (μ (U₀ * (U₀ * U₀))).toReal with hb₃
  have hb₃0 : 0 ≤ b₃ := ENNReal.toReal_nonneg
  have ha₀0 : 0 ≤ a₀ := ENNReal.toReal_nonneg
  set L : ℕ := ⌈2 * (m₄ / a₀ * b₃)⌉₊ + 1 with hL
  have hLpos : 0 < L := Nat.succ_pos _
  have hLlarge : m₄ / a₀ * b₃ / L ≤ 1 / 2 := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
    have : 2 * (m₄ / a₀ * b₃) ≤ L := (Nat.le_ceil _).trans (by rw [hL]; push_cast; linarith)
    rw [div_le_iff₀ hL0]
    linarith
  obtain ⟨W, hW, hWprod⟩ := exists_nhds_list_prod_mem L hU₀n
  set U₁ : Set G := W ∩ W⁻¹ with hU₁
  have hU₁n : U₁ ∈ 𝓝 (1 : G) := inter_mem hW (inv_mem_nhds_one G hW)
  have hU₁inv : U₁⁻¹ = U₁ := by rw [hU₁, Set.inter_inv, inv_inv, Set.inter_comm]
  have hev : ∀ᶠ k in 𝓝 (1 : G), ∀ y ∈ closure B.Ub, y⁻¹ * k * y ∈ U₁ := by
    refine B.isCompact_closure.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
    have ht : Tendsto (fun z : G × G => z.2⁻¹ * z.1 * z.2) (𝓝 (1, y)) (𝓝 1) := by
      simpa using hc.tendsto (1, y)
    exact ht hU₁n
  set U₂ : Set G := {k | ∀ y ∈ closure B.Ub, y⁻¹ * k * y ∈ U₁} ∩ U₀ with hU₂
  have hU₂n : U₂ ∈ 𝓝 (1 : G) := inter_mem hev hU₀n
  obtain ⟨c₂, hc₂1, hc₂⟩ := B.escNorm_le hU₀Ub hU₂n
  have hS₃Ub : U₀ * (U₀ * U₀) ⊆ B.Ub :=
    (Set.mul_subset_mul hU₀S₂ subset_rfl).trans hS₄
  exact ⟨{
    B := B
    U₀ := U₀
    U₁ := U₁
    U₂ := U₂
    L := L
    m₄ := m₄
    c₂ := c₂
    isOpen_U₀ := hU₀o
    one_mem_U₀ := h1
    inv_U₀ := hinv
    S₄_sub := hS₄
    L_pos := hLpos
    inv_U₁ := hU₁inv
    prod_mem := fun l hl hlen => hWprod l (fun h hh => (hl h hh).1) hlen
    U₂_sub := Set.inter_subset_right
    conj_mem := fun k hk y hy => hk.1 y (subset_closure (hS₃Ub hy))
    m₄_nonneg := by linarith
    escNorm_le_m₄ := hm₄
    c₂_nonneg := by linarith
    escNorm_le_c₂ := hc₂
    L_large := hLlarge }, rfl⟩
theorem NSSBase.exists_escNorm_prod_le [LocallyCompactSpace G] (B : NSSBase G) :
    ∃ U₀ : Set G, IsOpen U₀ ∧ (1 : G) ∈ U₀ ∧ U₀⁻¹ = U₀ ∧ U₀ ^ 4 ⊆ B.Ub ∧
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ l : List G, escNorm U₀ l.prod ≤ K₀ * (l.map (escNorm U₀)).sum := by
  borelize G
  obtain ⟨D, rfl⟩ := B.exists_gleasonData (Measure.haar : Measure G)
  refine ⟨D.U₀, D.isOpen_U₀, D.one_mem_U₀, D.inv_U₀, ?_, 2 * D.Bc + 1,
    by linarith [D.Bc_nonneg], D.escNorm_prod_le⟩
  have : D.U₀ ^ 4 = D.U₀ * D.U₀ * (D.U₀ * D.U₀) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this]
  exact D.S₄_sub
end Main
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped Pointwise
namespace GleasonAux
section ProdInf
variable {G : Type*} [Group G]
def prodInf (ν : G → ℝ) (g : G) : ℝ := ⨅ l : {l : List G // l.prod = g}, (l.1.map ν).sum
variable {ν : G → ℝ}
instance nonempty_factorisation (g : G) : Nonempty {l : List G // l.prod = g} :=
  ⟨⟨[g], by simp⟩⟩
theorem bddBelow_prodInf (hν : ∀ g, 0 ≤ ν g) (g : G) :
    BddBelow (Set.range fun l : {l : List G // l.prod = g} => (l.1.map ν).sum) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact sum_map_nonneg hν l.1⟩
theorem prodInf_nonneg (hν : ∀ g, 0 ≤ ν g) (g : G) : 0 ≤ prodInf ν g :=
  Real.iInf_nonneg fun l => sum_map_nonneg hν l.1
theorem prodInf_le (hν : ∀ g, 0 ≤ ν g) {g : G} (l : List G) (hl : l.prod = g) :
    prodInf ν g ≤ (l.map ν).sum :=
  ciInf_le (bddBelow_prodInf hν g) ⟨l, hl⟩
theorem prodInf_le_self (hν : ∀ g, 0 ≤ ν g) (g : G) : prodInf ν g ≤ ν g := by
  simpa using prodInf_le hν [g] (by simp)
theorem prodInf_one (hν : ∀ g, 0 ≤ ν g) : prodInf ν (1 : G) = 0 :=
  le_antisymm (by simpa using prodInf_le hν (g := (1 : G)) [] rfl) (prodInf_nonneg hν 1)
theorem prodInf_mul_le (hν : ∀ g, 0 ≤ ν g) (g h : G) :
    prodInf ν (g * h) ≤ prodInf ν g + prodInf ν h := by
  have key : ∀ (l₁ : {l : List G // l.prod = g}) (l₂ : {l : List G // l.prod = h}),
      prodInf ν (g * h) ≤ (l₁.1.map ν).sum + (l₂.1.map ν).sum := by
    intro l₁ l₂
    have := prodInf_le hν (l₁.1 ++ l₂.1) (by rw [List.prod_append, l₁.2, l₂.2])
    simpa [List.map_append, List.sum_append] using this
  have h1 : ∀ l₁ : {l : List G // l.prod = g},
      prodInf ν (g * h) - (l₁.1.map ν).sum ≤ prodInf ν h :=
    fun l₁ => le_ciInf fun l₂ => by linarith [key l₁ l₂]
  have h2 : prodInf ν (g * h) - prodInf ν h ≤ prodInf ν g :=
    le_ciInf fun l₁ => by linarith [h1 l₁]
  linarith
theorem prodInf_inv_le (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g) (g : G) :
    prodInf ν g⁻¹ ≤ prodInf ν g := by
  refine le_ciInf fun l => ?_
  have hl : ((l.1.map fun x => x⁻¹).reverse).prod = g⁻¹ := by
    rw [← List.prod_inv_reverse, l.2]
  refine (prodInf_le hν _ hl).trans (le_of_eq ?_)
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 2
  funext x
  simp [hsymm]
theorem prodInf_inv (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g) (g : G) :
    prodInf ν g⁻¹ = prodInf ν g :=
  le_antisymm (prodInf_inv_le hν hsymm g) (by simpa using prodInf_inv_le hν hsymm g⁻¹)
theorem prodInf_pow_le (hν : ∀ g, 0 ≤ ν g) (g : G) (n : ℕ) :
    prodInf ν (g ^ n) ≤ n * prodInf ν g := by
  induction n with
  | zero => simp [prodInf_one hν]
  | succ n ih =>
    rw [pow_succ]
    calc prodInf ν (g ^ n * g) ≤ prodInf ν (g ^ n) + prodInf ν g := prodInf_mul_le hν _ _
      _ ≤ n * prodInf ν g + prodInf ν g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * prodInf ν g := by push_cast; ring
theorem le_mul_prodInf {K : ℝ} (hK : 0 < K)
    (h : ∀ l : List G, ν l.prod ≤ K * (l.map ν).sum) (g : G) : ν g ≤ K * prodInf ν g := by
  have : ν g / K ≤ prodInf ν g := le_ciInf fun l => by
    rw [div_le_iff₀ hK]
    have := h l.1
    rw [l.2] at this
    linarith
  rwa [div_le_iff₀ hK, mul_comm] at this
end ProdInf
end GleasonAux
open GleasonAux
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem NSSBase.nonempty_weakGleasonNorm_of_prod_le (B : NSSBase G) {U₀ : Set G}
    (hU₀o : IsOpen U₀) (h1 : (1 : G) ∈ U₀) (hinv : U₀⁻¹ = U₀) (hU₀B : U₀ ⊆ B.Ub) {K₀ : ℝ}
    (hK₀ : 1 ≤ K₀) (hK : ∀ l : List G, escNorm U₀ l.prod ≤ K₀ * (l.map (escNorm U₀)).sum) :
    Nonempty (WeakGleasonNorm G) := by
  set N : G → ℝ := prodInf (escNorm U₀) with hNdef
  have hν : ∀ g, 0 ≤ escNorm U₀ g := escNorm_nonneg U₀
  have hsymm : ∀ g, escNorm U₀ g⁻¹ = escNorm U₀ g := escNorm_inv hinv
  have hK₀pos : 0 < K₀ := by linarith
  have hN0 : ∀ g, 0 ≤ N g := prodInf_nonneg hν
  have hNle : ∀ g, N g ≤ escNorm U₀ g := prodInf_le_self hν
  have hleN : ∀ g, escNorm U₀ g ≤ K₀ * N g := le_mul_prodInf hK₀pos hK
  have hN1 : N 1 = 0 := prodInf_one hν
  have hNinv : ∀ g, N g⁻¹ = N g := prodInf_inv hν hsymm
  have hNmul : ∀ g h, N (g * h) ≤ N g + N h := prodInf_mul_le hν
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds h1
  have hsmall : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, {g | N g < r} ⊆ U := by
    intro U hU
    obtain ⟨m, hm⟩ := B.exists_pow_mem hU₀B hU
    refine ⟨(K₀ * (m + 1))⁻¹, by positivity, fun g hg => hm g fun i hi him => ?_⟩
    apply pow_mem_of_mul_escNorm_lt hi
    have hg' : N g < (K₀ * (m + 1))⁻¹ := hg
    have h3 : escNorm U₀ g < ((m : ℝ) + 1)⁻¹ := by
      calc escNorm U₀ g ≤ K₀ * N g := hleN g
        _ < K₀ * (K₀ * (m + 1))⁻¹ := by gcongr
        _ = ((m : ℝ) + 1)⁻¹ := by field_simp
    have h4 : (i : ℝ) ≤ m := by exact_mod_cast him
    have h5 := hν g
    calc (i : ℝ) * escNorm U₀ g ≤ m * escNorm U₀ g := by gcongr
      _ ≤ m * ((m : ℝ) + 1)⁻¹ := by gcongr
      _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith
  have hnhds : ∀ r > 0, {g | N g < r} ∈ 𝓝 (1 : G) := by
    intro r hr
    filter_upwards [setOf_escNorm_le_mem_nhds hU₀n (half_pos hr)] with g hg
    exact (hNle g).trans_lt (lt_of_le_of_lt hg (half_lt_self hr))
  obtain ⟨V, hVo, hV1, hVV⟩ := exists_open_nhds_one_mul_subset hU₀n
  set U₁ : Set G := V ∩ V⁻¹ with hU₁
  have hU₁n : U₁ ∈ 𝓝 (1 : G) :=
    inter_mem (hVo.mem_nhds hV1) (inv_mem_nhds_one G (hVo.mem_nhds hV1))
  have hU₁inv : U₁⁻¹ = U₁ := by rw [hU₁, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₁U₀ : U₁ * U₁ ⊆ U₀ :=
    (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_left).trans hVV
  have h1U₁ : (1 : G) ∈ U₁ := mem_of_mem_nhds hU₁n
  have hU₁sub : U₁ ⊆ U₀ := fun x hx => hU₁U₀ ⟨x, hx, 1, h1U₁, mul_one x⟩
  obtain ⟨c₁, hc₁, hc₁le⟩ := B.escNorm_le hU₀B hU₁n
  obtain ⟨r₁, hr₁, hr₁sub⟩ := hsmall U₁ hU₁n
  set C : ℝ := max 2 (max (2 * K₀ * c₁) (2 / r₁)) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hCK : 2 * K₀ * c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCr : 2 / r₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCinv : C⁻¹ < r₁ := by
    rw [inv_lt_comm₀ hC0 hr₁]
    calc r₁⁻¹ < 2 / r₁ := by
          rw [div_eq_mul_inv]; linarith [inv_pos.2 hr₁]
      _ ≤ C := hCr
  have hescape : ∀ (g : G) (n : ℕ), (n : ℝ) * N g ≤ C⁻¹ → (n : ℝ) * N g ≤ C * N (g ^ n) := by
    intro g n hgn
    rcases eq_or_ne g 1 with rfl | hg
    · rw [hN1, mul_zero]; exact mul_nonneg hC0.le (hN0 _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_mul]; exact mul_nonneg hC0.le (hN0 _)
    have hpow : ∀ i : ℕ, 1 ≤ i → i ≤ n → g ^ i ∈ U₁ := by
      intro i _ hin
      refine hr₁sub ?_
      show N (g ^ i) < r₁
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hin
      calc N (g ^ i) ≤ i * N g := prodInf_pow_le hν g i
        _ ≤ n * N g := by gcongr; exact hN0 g
        _ ≤ C⁻¹ := hgn
        _ < r₁ := hCinv
    rcases escNorm_cases U₀ g with ⟨he, -⟩ | ⟨m, hm, hgm, -, he⟩
    · exact absurd (B.eq_one_of_escNorm_eq_zero hU₀B he) hg
    have hnm : n < m := by
      by_contra hmn
      push Not at hmn
      exact hgm (hU₁sub (hpow m hm hmn))
    set q := m / n + 1 with hq
    have hqn_gt : m < q * n := by rw [hq, add_mul, one_mul]; exact Nat.lt_div_mul_add hn
    have hqn_le : q * n ≤ m + n := by
      rw [hq, add_mul, one_mul]; have := Nat.div_mul_le_self m n; omega
    have hq1 : 1 ≤ q := Nat.le_add_left 1 _
    have hnot : (g ^ n) ^ q ∉ U₁ := by
      intro hmem
      have hi1 : 1 ≤ q * n - m := by omega
      have hin : q * n - m ≤ n := by omega
      have e : g ^ m = g ^ (n * q) * (g ^ (q * n - m))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← pow_add]
        congr 1
        rw [mul_comm n q]
        omega
      have hi : g ^ (q * n - m) ∈ U₁⁻¹ := by rw [hU₁inv]; exact hpow _ hi1 hin
      apply hgm
      rw [e]
      refine hU₁U₀ (Set.mul_mem_mul ?_ (Set.mem_inv.1 hi))
      rwa [pow_mul]
    have hesc : (q : ℝ)⁻¹ ≤ escNorm U₁ (g ^ n) := inv_le_escNorm_of_pow_notMem hq1 hnot
    have hqm : (q : ℝ) * n ≤ 2 * m := by exact_mod_cast (by omega : q * n ≤ 2 * m)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    calc (n : ℝ) * N g ≤ n * escNorm U₀ g := by gcongr; exact hNle g
      _ = n / m := by rw [he, div_eq_mul_inv]
      _ ≤ 2 / q := by rw [div_le_div_iff₀ hm0 hq0]; linarith
      _ ≤ 2 * escNorm U₁ (g ^ n) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ 2 * (c₁ * escNorm U₀ (g ^ n)) := by gcongr; exact hc₁le _
      _ ≤ 2 * (c₁ * (K₀ * N (g ^ n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hleN _) (by linarith))
            (by norm_num)
      _ = 2 * K₀ * c₁ * N (g ^ n) := by ring
      _ ≤ C * N (g ^ n) := by gcongr; exact hN0 _
  exact ⟨{
    N := N
    C := C
    two_le_C := hC2
    map_one := hN1
    map_inv := hNinv
    mul_le := hNmul
    eq_one := fun g hg => B.eq_one_of_escNorm_eq_zero hU₀B
      (le_antisymm (by simpa [hg] using hleN g) (hν g))
    continuous := WeakGleasonNorm.continuous_of_mul_le hNinv hNmul hnhds
    small_subset := hsmall
    escape := hescape }⟩
theorem nonempty_weakGleasonNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (h : NoSmallSubgroups G) :
    Nonempty (WeakGleasonNorm G) := by
  obtain ⟨B⟩ := exists_nssBase h
  obtain ⟨U₀, hU₀o, h1, hinv, hU₀4, K₀, hK₀, hK⟩ := B.exists_escNorm_prod_le
  have hU₀B : U₀ ⊆ B.Ub := by
    refine subset_trans ?_ hU₀4
    have h3 : (1 : G) ∈ U₀ ^ 3 := by simpa using Set.pow_mem_pow (n := 3) h1
    intro x hx
    rw [pow_succ]
    exact ⟨1, h3, x, hx, one_mul x⟩
  exact B.nonempty_weakGleasonNorm_of_prod_le hU₀o h1 hinv hU₀B hK₀ hK
end Main
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open MeasureTheory Filter Topology Set
open scoped Pointwise ENNReal
namespace WeakGleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G)
theorem N_le_of_pow_le_mul {x : G} {δ a : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hδ0 : 0 ≤ δ)
    (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * a ≤ 1 → 𝒩.N (x ^ m) ≤ δ) :
    𝒩.N x ≤ 2 * 𝒩.C * δ * a := by
  rcases ha.eq_or_lt with rfl | hapos
  · have : x = 1 := 𝒩.eq_one_of_forall_pow_le hδ fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hδ0
      · exact hx m hm (by simp)
    simp [this]
  · set n := ⌊a⁻¹⌋₊ with hn
    have hinv2 : 2 ≤ a⁻¹ := by
      rw [le_inv_comm₀ two_pos hapos]; linarith
    have hn1 : 1 ≤ n := by rw [hn, Nat.one_le_floor_iff]; linarith
    have hnle : (n : ℝ) ≤ a⁻¹ := Nat.floor_le (by positivity)
    have hnlt : a⁻¹ < n + 1 := Nat.lt_floor_add_one _
    have h := 𝒩.N_le_of_pow_le hδ hn1 fun m hm hmn => hx m hm (by
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      calc (m : ℝ) * a ≤ n * a := by gcongr
        _ ≤ a⁻¹ * a := by gcongr
        _ = 1 := inv_mul_cancel₀ hapos.ne')
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : 1 < a * (n + 1) := (inv_lt_iff_one_lt_mul₀' hapos).1 hnlt
    have h2 : 1 ≤ 2 * a * n := by nlinarith
    have hCδ : 0 ≤ 𝒩.C * δ := mul_nonneg 𝒩.C_pos.le hδ0
    calc 𝒩.N x ≤ 𝒩.C * δ / n := h
      _ ≤ 2 * 𝒩.C * δ * a := by
        rw [div_le_iff₀ hn0]
        nlinarith [mul_le_mul_of_nonneg_left h2 hCδ]
theorem N_conj_le_of_le {ε : ℝ} (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹) {y k : G}
    (hy : 𝒩.N y ≤ 2 * ε) (hk : 𝒩.N k ≤ ε / 2) : 𝒩.N (y⁻¹ * k * y) ≤ 10 * 𝒩.C * 𝒩.N k := by
  have h := 𝒩.N_le_of_pow_le_mul (x := y⁻¹ * k * y) (a := 𝒩.N k / ε) hε5 (by linarith)
    (div_nonneg (𝒩.nonneg k) hε.le) (by rw [div_le_iff₀ hε]; linarith) fun m _ hma => by
      have hmk : (m : ℝ) * 𝒩.N k ≤ ε := by
        rwa [mul_div_assoc', div_le_one hε] at hma
      have e : (y⁻¹ * k * y) ^ m = y⁻¹ * k ^ m * y := by
        simpa using conj_pow (i := m) (a := y⁻¹) (b := k)
      rw [e]
      have h1 := 𝒩.mul_le (y⁻¹ * k ^ m) y
      have h2 := 𝒩.mul_le y⁻¹ (k ^ m)
      have h3 := 𝒩.N_pow_le k m
      rw [𝒩.N_inv] at h2
      linarith
  calc 𝒩.N (y⁻¹ * k * y) ≤ 2 * 𝒩.C * (5 * ε) * (𝒩.N k / ε) := h
    _ = 10 * 𝒩.C * 𝒩.N k := by field_simp; ring
def bumpN (ε : ℝ) (x : G) : ℝ := max (1 - 𝒩.N x / ε) 0
variable {ε : ℝ}
theorem bumpN_nonneg (x : G) : 0 ≤ 𝒩.bumpN ε x := le_max_right _ _
theorem abs_bumpN_le (hε : 0 < ε) (x : G) : |𝒩.bumpN ε x| ≤ 1 := by
  rw [abs_of_nonneg (𝒩.bumpN_nonneg x)]
  refine max_le ?_ zero_le_one
  have := div_nonneg (𝒩.nonneg x) hε.le
  linarith
theorem bumpN_eq_zero (hε : 0 < ε) {x : G} (hx : ε ≤ 𝒩.N x) : 𝒩.bumpN ε x = 0 := by
  refine max_eq_right ?_
  have : 1 ≤ 𝒩.N x / ε := by rw [le_div_iff₀ hε]; linarith
  linarith
theorem N_lt_of_bumpN_ne_zero (hε : 0 < ε) {x : G} (hx : 𝒩.bumpN ε x ≠ 0) : 𝒩.N x < ε := by
  by_contra h
  exact hx (𝒩.bumpN_eq_zero hε (not_lt.1 h))
theorem half_le_bumpN (hε : 0 < ε) {x : G} (hx : 𝒩.N x ≤ ε / 2) : 1 / 2 ≤ 𝒩.bumpN ε x := by
  refine le_max_of_le_left ?_
  have : 𝒩.N x / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
  linarith
theorem abs_N_sub_N_inv_mul_le (g x : G) : |𝒩.N x - 𝒩.N (g⁻¹ * x)| ≤ 𝒩.N g := by
  have h1 := 𝒩.mul_le g (g⁻¹ * x)
  have h2 := 𝒩.mul_le g⁻¹ x
  rw [mul_inv_cancel_left] at h1
  rw [𝒩.N_inv] at h2
  rw [abs_le]; constructor <;> linarith
theorem abs_ldiff_bumpN_le (hε : 0 < ε) (g x : G) :
    |ldiff g (𝒩.bumpN ε) x| ≤ 𝒩.N g / ε := by
  rw [ldiff_apply, bumpN, bumpN]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - 𝒩.N x / ε - (1 - 𝒩.N (g⁻¹ * x) / ε) = -((𝒩.N x - 𝒩.N (g⁻¹ * x)) / ε) := by
    ring
  rw [e, abs_neg, abs_div, abs_of_pos hε]
  exact div_le_div_of_nonneg_right (𝒩.abs_N_sub_N_inv_mul_le g x) hε.le
theorem continuous_bumpN (ε : ℝ) : Continuous (𝒩.bumpN ε) :=
  ((continuous_const.sub (𝒩.continuous.div_const ε)).max continuous_const)
section Haar
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure]
omit [IsTopologicalGroup G] in
theorem measurable_bumpN (ε : ℝ) : Measurable (𝒩.bumpN ε) :=
  (𝒩.continuous_bumpN ε).measurable
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_lt_ne_top (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    μ {g | 𝒩.N g < ε} ≠ ∞ :=
  ((measure_mono fun g (hg : 𝒩.N g < ε) => (show 𝒩.N g ≤ 2 * ε by linarith)).trans_lt
    hK.measure_lt_top).ne
omit [IsTopologicalGroup G] in
theorem integrable_bumpN (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    Integrable (𝒩.bumpN ε) μ :=
  integrable_of_bdd_of_notMem_eq_zero (𝒩.measurable_bumpN ε) (𝒩.abs_bumpN_le hε)
    (𝒩.measure_lt_ne_top μ hε hK) fun _ hy => 𝒩.bumpN_eq_zero hε (not_lt.1 hy)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem abs_conv_bumpN_le (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) (x : G) :
    |conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) x| ≤ (μ {g | 𝒩.N g < ε}).toReal := by
  have := abs_conv_le (μ := μ) (S := {g | 𝒩.N g < ε}) (𝒩.measure_lt_ne_top μ hε hK)
    (fun y _ => 𝒩.abs_bumpN_le hε y) (fun _ hy => 𝒩.bumpN_eq_zero hε (not_lt.1 hy))
    (𝒩.abs_bumpN_le hε) x
  rwa [one_mul, one_mul] at this
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem N_lt_of_conv_bumpN_ne_zero (hε : 0 < ε) {x : G}
    (hx : conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) x ≠ 0) : 𝒩.N x < 2 * ε := by
  have hsupp : Function.support (𝒩.bumpN ε) ⊆ {g | 𝒩.N g < ε} :=
    fun y hy => 𝒩.N_lt_of_bumpN_ne_zero hε hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_of_conv_ne_zero hsupp hsupp hx
  have ha' : 𝒩.N a < ε := ha
  have hb' : 𝒩.N b < ε := hb
  linarith [𝒩.mul_le a b]
theorem conv_bumpN_one_pos (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    0 < conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1 := by
  set U : Set G := {g | 𝒩.N g < ε / 2}
  have hUo : IsOpen U := 𝒩.isOpen_setOf_lt _
  have hU1 : (1 : G) ∈ U := by
    show 𝒩.N 1 < ε / 2
    rw [𝒩.N_one]; linarith
  have hUfin : μ U ≠ ∞ :=
    ((measure_mono fun g (hg : 𝒩.N g < ε / 2) => (show 𝒩.N g ≤ 2 * ε by linarith)).trans_lt
      hK.measure_lt_top).ne
  have hUpos : 0 < (μ U).toReal := ENNReal.toReal_pos (hUo.measure_pos μ ⟨1, hU1⟩).ne' hUfin
  have h := le_conv (μ := μ) (U := U) (c := 1 / 4) hUo.measurableSet (𝒩.integrable_bumpN μ hε hK)
    (𝒩.measurable_bumpN ε) (𝒩.abs_bumpN_le hε) 𝒩.bumpN_nonneg 𝒩.bumpN_nonneg (x := 1)
    fun y hy => by
      have hy' : 𝒩.N y ≤ ε / 2 := (show 𝒩.N y < ε / 2 from hy).le
      have h1 := 𝒩.half_le_bumpN hε hy'
      have h2 := 𝒩.half_le_bumpN hε (x := y⁻¹ * 1) (by rw [mul_one, 𝒩.N_inv]; exact hy')
      nlinarith
  have : 0 < 1 / 4 * (μ U).toReal := by positivity
  linarith
theorem abs_ldiff_ldiff_conv_le (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {g k : G} (hg : 𝒩.N g ≤ ε) (hk : 𝒩.N k ≤ ε / 2)
    (x : G) :
    |ldiff k (ldiff g (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε))) x|
      ≤ 10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2 * 𝒩.N g * 𝒩.N k := by
  rw [ldiff_ldiff_conv (𝒩.integrable_bumpN μ hε hK) (𝒩.measurable_bumpN ε)
    (𝒩.abs_bumpN_le hε) g k x]
  have hC := 𝒩.C_pos
  have hNg := 𝒩.nonneg g
  have hNk := 𝒩.nonneg k
  refine (abs_integral_le_mul_measure (S := {y | 𝒩.N y ≤ 2 * ε}) hK.measure_lt_top.ne
    (c := 𝒩.N g / ε * (10 * 𝒩.C * 𝒩.N k / ε)) (fun y hy => ?_) (fun y hy => ?_)).trans
    (le_of_eq ?_)
  · rw [abs_mul]
    have hy' : 𝒩.N y ≤ 2 * ε := hy
    have h1 := 𝒩.abs_ldiff_bumpN_le hε g y
    have h2 := 𝒩.abs_ldiff_bumpN_le hε (y⁻¹ * k * y) (y⁻¹ * x)
    have h3 := 𝒩.N_conj_le_of_le hε hε5 hy' hk
    refine mul_le_mul h1 (h2.trans ?_) (abs_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right h3 hε.le
  · have hy' : 2 * ε < 𝒩.N y := lt_of_not_ge hy
    have h1 : 𝒩.bumpN ε y = 0 := 𝒩.bumpN_eq_zero hε (by linarith)
    have h2 : 𝒩.bumpN ε (g⁻¹ * y) = 0 := 𝒩.bumpN_eq_zero hε (by
      have := 𝒩.mul_le g (g⁻¹ * y)
      rw [mul_inv_cancel_left] at this
      linarith)
    rw [ldiff_apply, h1, h2, sub_zero, zero_mul]
  · field_simp
theorem tnorm_conv_commutator_le (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {g h : G} (hg : 𝒩.N g ≤ ε / 2) (hh : 𝒩.N h ≤ ε / 2) :
    tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) (g⁻¹ * h⁻¹ * g * h)
      ≤ 2 * (10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2) * 𝒩.N g * 𝒩.N h := by
  have hB := 𝒩.abs_conv_bumpN_le μ hε hK
  have hg' : 𝒩.N g ≤ ε := by linarith
  have hh' : 𝒩.N h ≤ ε := by linarith
  have a := tnorm_le fun x => 𝒩.abs_ldiff_ldiff_conv_le μ hε hε5 hK hg' hh x
  have b := tnorm_le fun x => 𝒩.abs_ldiff_ldiff_conv_le μ hε hε5 hK hh' hg x
  refine (tnorm_commutator_le hB g h).trans ?_
  linarith
theorem N_le_tnorm (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {x : G}
    (hx : tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) x
      ≤ conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1 / 4) :
    𝒩.N x ≤ 8 * 𝒩.C * ε / conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1
      * tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) x := by
  have hB := 𝒩.abs_conv_bumpN_le μ hε hK
  have hp0 := 𝒩.conv_bumpN_one_pos μ hε hK
  have hsupp := fun y => 𝒩.N_lt_of_conv_bumpN_ne_zero μ hε (x := y)
  generalize conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) = φ at hB hp0 hsupp hx ⊢
  have hs0 : 0 ≤ tnorm φ x := tnorm_nonneg φ x
  have h2ε : 2 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹ := by linarith
  have h := 𝒩.N_le_of_pow_le_mul (x := x) (a := 2 * tnorm φ x / φ 1) h2ε (by linarith)
    (by positivity) (by rw [div_le_iff₀ hp0]; linarith) fun m _ hma => by
      have hms : (m : ℝ) * tnorm φ x ≤ φ 1 / 2 := by
        rw [mul_div_assoc', div_le_one hp0] at hma; linarith
      have h1 : |ldiff (x⁻¹ ^ m) φ 1| ≤ tnorm φ (x⁻¹ ^ m) := abs_ldiff_le_tnorm hB _ 1
      have h2 : tnorm φ (x⁻¹ ^ m) ≤ m * tnorm φ x⁻¹ := tnorm_pow_le hB _ _
      rw [tnorm_inv hB] at h2
      have h3 : ldiff (x⁻¹ ^ m) φ 1 = φ 1 - φ (x ^ m) := by
        simp [ldiff_apply, inv_pow]
      refine (hsupp _ fun h0 => ?_).le
      rw [h3, h0, sub_zero, abs_of_pos hp0] at h1
      linarith
  calc 𝒩.N x ≤ 2 * 𝒩.C * (2 * ε) * (2 * tnorm φ x / φ 1) := h
    _ = 8 * 𝒩.C * ε / φ 1 * tnorm φ x := by ring
include μ in
theorem exists_commutator_le_of_haar (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    ∃ K c : ℝ, 0 < c ∧ ∀ g h : G, 𝒩.N g ≤ c → 𝒩.N h ≤ c →
      𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h := by
  set φ := conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) with hφ
  set p := φ 1 with hp
  set K₈ := 10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2 with hK₈
  have hp0 : 0 < p := 𝒩.conv_bumpN_one_pos μ hε hK
  have hK₈0 : 0 ≤ K₈ := by have := 𝒩.C_pos; positivity
  set c := min (ε / 2) (min 1 (p / (8 * K₈ + 1))) with hc
  have hc0 : 0 < c := by positivity
  have hcε : c ≤ ε / 2 := min_le_left _ _
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcp : c ≤ p / (8 * K₈ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨8 * 𝒩.C * ε / p * (2 * K₈), c, hc0, fun g h hg hh => ?_⟩
  have hNg := 𝒩.nonneg g
  have hNh := 𝒩.nonneg h
  have hcomm := 𝒩.tnorm_conv_commutator_le μ hε hε5 hK (hg.trans hcε) (hh.trans hcε)
  rw [← hφ, ← hK₈] at hcomm
  have hsmall : 2 * K₈ * 𝒩.N g * 𝒩.N h ≤ p / 4 := by
    have e1 : 2 * K₈ * 𝒩.N g * 𝒩.N h ≤ 2 * K₈ * c * c := by gcongr
    have e2 : 2 * K₈ * c * c ≤ 2 * K₈ * c := by
      have := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 2 * K₈ * c)
      linarith
    have e3 : 2 * K₈ * c ≤ 2 * K₈ * (p / (8 * K₈ + 1)) := by gcongr
    have e4 : 2 * K₈ * (p / (8 * K₈ + 1)) ≤ p / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h1 := 𝒩.N_le_tnorm μ hε hε5 hK (x := g⁻¹ * h⁻¹ * g * h) (by
    rw [← hφ, ← hp]; linarith)
  rw [← hφ, ← hp] at h1
  have hcoef : 0 ≤ 8 * 𝒩.C * ε / p := by have := 𝒩.C_pos; positivity
  calc 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ 8 * 𝒩.C * ε / p * tnorm φ (g⁻¹ * h⁻¹ * g * h) := h1
    _ ≤ 8 * 𝒩.C * ε / p * (2 * K₈ * 𝒩.N g * 𝒩.N h) := by gcongr
    _ = 8 * 𝒩.C * ε / p * (2 * K₈) * 𝒩.N g * 𝒩.N h := by ring
end Haar
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
theorem exists_commutator_le :
    ∃ K c : ℝ, 0 < c ∧ ∀ g h : G, 𝒩.N g ≤ c → 𝒩.N h ≤ c →
      𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h := by
  borelize G
  obtain ⟨r₀, hr₀, hK₀⟩ := 𝒩.exists_isCompact_le
  have hδ : 0 < (2 * 𝒩.C ^ 2)⁻¹ := by have := 𝒩.C_pos; positivity
  set ε := min (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5) with hε
  have hε0 : 0 < ε := by positivity
  have hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹ := by
    have := min_le_right (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5); linarith
  have hεr : 2 * ε ≤ r₀ := by
    have := min_le_left (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5); linarith
  exact 𝒩.exists_commutator_le_of_haar (Measure.haar : Measure G) hε0 hε5
    (𝒩.isCompact_setOf_le_of_le hK₀ hεr)
include 𝒩 in
theorem exists_gleasonNorm_N_eq : ∃ 𝒢 : GleasonNorm G, 𝒢.N = 𝒩.N := by
  obtain ⟨K, c, hc, h⟩ := 𝒩.exists_commutator_le
  exact ⟨𝒩.toGleasonNorm hc h, rfl⟩
include 𝒩 in
theorem nonempty_gleasonNorm : Nonempty (GleasonNorm G) :=
  let ⟨𝒢, _⟩ := 𝒩.exists_gleasonNorm_N_eq
  ⟨𝒢⟩
end WeakGleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
namespace GleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒢 : GleasonNorm G)
theorem N_conj_le {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.N (h * g * h⁻¹) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N g := by
  have h1 := 𝒢.commutator g h⁻¹ hg (by rwa [𝒢.N_inv])
  have h2 := 𝒢.mul_le g (g⁻¹ * h⁻¹⁻¹ * g * h⁻¹)
  rw [show g * (g⁻¹ * h⁻¹⁻¹ * g * h⁻¹) = h * g * h⁻¹ by group] at h2
  rw [𝒢.N_inv] at h1
  nlinarith
theorem N_conj_le' {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.N (h⁻¹ * g * h) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N g := by
  have := 𝒢.N_conj_le hg (h := h⁻¹) (by rwa [𝒢.N_inv])
  rwa [inv_inv, 𝒢.N_inv] at this
theorem d_mul_right_le {a b k : G} (hab : 𝒢.d a b ≤ 𝒢.C⁻¹) (hk : 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (a * k) (b * k) ≤ (1 + 𝒢.C * 𝒢.N k) * 𝒢.d a b := by
  have := 𝒢.N_conj_le' hab hk
  simp only [WeakGleasonNorm.d_def] at this ⊢
  rwa [show (a * k)⁻¹ * (b * k) = k⁻¹ * (a⁻¹ * b) * k by group]
theorem d_conj_le {a b k : G} (hab : 𝒢.d a b ≤ 𝒢.C⁻¹) (hk : 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (k * a * k⁻¹) (k * b * k⁻¹) ≤ (1 + 𝒢.C * 𝒢.N k) * 𝒢.d a b := by
  have := 𝒢.N_conj_le hab hk
  simp only [WeakGleasonNorm.d_def] at this ⊢
  rwa [show (k * a * k⁻¹)⁻¹ * (k * b * k⁻¹) = k * (a⁻¹ * b) * k⁻¹ by group]
theorem d_mul_comm_le {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g * h) (h * g) ≤ 𝒢.C * 𝒢.N g * 𝒢.N h := by
  have := 𝒢.commutator h g hh hg
  rw [WeakGleasonNorm.d_def, show (g * h)⁻¹ * (h * g) = h⁻¹ * g⁻¹ * h * g by group]
  linarith
theorem d_step_le {g h : G} {n : ℕ} (hg : ((n : ℝ) + 1) * 𝒢.N g ≤ 𝒢.C⁻¹)
    (hh : ((n : ℝ) + 1) * 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n) ≤ 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h := by
  have hC := 𝒢.C_pos
  have hx := 𝒢.nonneg g
  have hy := 𝒢.nonneg h
  have hgn := 𝒢.N_pow_le g n
  have hhn := 𝒢.N_pow_le h n
  have hgn0 := 𝒢.nonneg (g ^ n)
  have hhn0 := 𝒢.nonneg (h ^ n)
  have hgnC : 𝒢.N (g ^ n) ≤ 𝒢.C⁻¹ := hgn.trans (by nlinarith)
  have hhnC : 𝒢.N (h ^ n) ≤ 𝒢.C⁻¹ := hhn.trans (by nlinarith)
  have hhC : 𝒢.N h ≤ 𝒢.C⁻¹ := le_trans (by nlinarith) hh
  have hcomm := 𝒢.d_mul_comm_le hgnC hhC
  have hCinv : 𝒢.C * 𝒢.C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
  have hd : 𝒢.d (g ^ n * h) (h * g ^ n) ≤ 𝒢.C⁻¹ := by
    refine hcomm.trans ?_
    calc 𝒢.C * 𝒢.N (g ^ n) * 𝒢.N h ≤ 𝒢.C * 𝒢.C⁻¹ * 𝒢.C⁻¹ := by gcongr
      _ = 𝒢.C⁻¹ := by rw [hCinv, one_mul]
  have hstep := 𝒢.d_mul_right_le hd hhnC
  have h1 : 1 + 𝒢.C * 𝒢.N (h ^ n) ≤ 2 := by
    have : 𝒢.C * 𝒢.N (h ^ n) ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
    linarith
  have h2 : 𝒢.C * 𝒢.N (g ^ n) * 𝒢.N h ≤ 𝒢.C * (n * 𝒢.N g) * 𝒢.N h := by gcongr
  calc 𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n)
      ≤ (1 + 𝒢.C * 𝒢.N (h ^ n)) * 𝒢.d (g ^ n * h) (h * g ^ n) := hstep
    _ ≤ 2 * (𝒢.C * (n * 𝒢.N g) * 𝒢.N h) := by
        gcongr
        · exact 𝒢.d_nonneg _ _
        · exact hcomm.trans h2
    _ = 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h := by ring
theorem d_pow_mul_pow_le {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ 𝒢.C⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g ^ n * h ^ n) ((g * h) ^ n) ≤ 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := 𝒢.nonneg g
    have hy := 𝒢.nonneg h
    have hC := 𝒢.C_pos
    push_cast at hg hh ⊢
    have ih' := ih (by nlinarith) (by nlinarith)
    have hstep := 𝒢.d_step_le hg hh
    have e1 : g ^ (n + 1) * h ^ (n + 1) = g * (g ^ n * h * h ^ n) := by
      rw [pow_succ', pow_succ']; group
    have e2 : g * h * (g ^ n * h ^ n) = g * (h * g ^ n * h ^ n) := by group
    have e3 : (g * h) ^ (n + 1) = g * h * (g * h) ^ n := pow_succ' _ _
    have hmid1 : 𝒢.d (g * (g ^ n * h * h ^ n)) (g * (h * g ^ n * h ^ n)) =
        𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n) := 𝒢.d_mul_left _ _ _
    have hmid2 : 𝒢.d (g * (h * g ^ n * h ^ n)) (g * h * (g * h) ^ n) =
        𝒢.d (g ^ n * h ^ n) ((g * h) ^ n) := by
      rw [← e2]; exact 𝒢.d_mul_left _ _ _
    have t1 := 𝒢.d_triangle (g * (g ^ n * h * h ^ n)) (g * (h * g ^ n * h ^ n))
      (g * h * (g * h) ^ n)
    rw [e1, e3]
    have hsq : 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h + 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h ≤
        2 * 𝒢.C * ((n : ℝ) + 1) ^ 2 * 𝒢.N g * 𝒢.N h := by
      have : 0 ≤ 2 * 𝒢.C * 𝒢.N g * 𝒢.N h := by positivity
      nlinarith
    linarith
theorem d_pow_mul_pow_le_pow {a b : G} {n : ℕ} (ha : (n : ℝ) * 𝒢.N a ≤ 𝒢.C⁻¹)
    (hb : (n : ℝ) * 𝒢.N b ≤ 𝒢.C⁻¹) :
    𝒢.d (a ^ n * b ^ n) ((a * b) ^ n) ≤ 2 * 𝒢.C ^ 3 * 𝒢.N (a ^ n) * 𝒢.N (b ^ n) := by
  have hC := 𝒢.C_pos
  have h1 := 𝒢.escape a n ha
  have h2 := 𝒢.escape b n hb
  have hna : 0 ≤ (n : ℝ) * 𝒢.N a := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg a)
  have hnb : 0 ≤ (n : ℝ) * 𝒢.N b := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg b)
  refine (𝒢.d_pow_mul_pow_le ha hb).trans ?_
  calc 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N a * 𝒢.N b = 2 * 𝒢.C * ((n : ℝ) * 𝒢.N a) * ((n : ℝ) * 𝒢.N b) := by
        ring
    _ ≤ 2 * 𝒢.C * (𝒢.C * 𝒢.N (a ^ n)) * (𝒢.C * 𝒢.N (b ^ n)) := by
        have := 𝒢.nonneg (a ^ n)
        gcongr
    _ = 2 * 𝒢.C ^ 3 * 𝒢.N (a ^ n) * 𝒢.N (b ^ n) := by ring
private theorem d_pow_aux {h k : G} {n : ℕ} (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hk : (n : ℝ) * 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (h ^ n * k ^ n) ((h * k) ^ n) ≤ (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hx := 𝒢.nonneg h
  have hy := 𝒢.nonneg k
  have h4 : (4 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have ha := 𝒢.d_pow_mul_pow_le (hh.trans h4) hk
  refine ha.trans ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N h * 𝒢.N k = 2 * 𝒢.C * (n * 𝒢.N h) * (n * 𝒢.N k) := by
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hnk : 0 ≤ (n : ℝ) * 𝒢.N k := by positivity
  calc 2 * 𝒢.C * (n * 𝒢.N h) * (n * 𝒢.N k) * (2 * 𝒢.C)
      ≤ 2 * 𝒢.C * (4 * 𝒢.C ^ 2)⁻¹ * (n * 𝒢.N k) * (2 * 𝒢.C) := by gcongr
    _ = n * 𝒢.N k := by field_simp; ring
private theorem small_aux {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) : (n : ℝ) * 𝒢.N (h⁻¹ * g) ≤ 𝒢.C⁻¹ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk := 𝒢.mul_le h⁻¹ g
  rw [𝒢.N_inv] at hk
  have h2 : 2 * (4 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hC]
    nlinarith
  calc (n : ℝ) * 𝒢.N (h⁻¹ * g) ≤ n * (𝒢.N h + 𝒢.N g) := by gcongr
    _ ≤ 2 * (4 * 𝒢.C ^ 2)⁻¹ := by linarith
    _ ≤ 𝒢.C⁻¹ := h2
theorem mul_d_le_d_pow {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) :
    (n : ℝ) * 𝒢.d g h ≤ 2 * 𝒢.C * 𝒢.d (g ^ n) (h ^ n) := by
  have hC := 𝒢.C_pos
  have hsmall := 𝒢.small_aux hg hh
  obtain ⟨k, rfl⟩ : ∃ k, g = h * k := ⟨h⁻¹ * g, by group⟩
  rw [inv_mul_cancel_left] at hsmall
  have haux := 𝒢.d_pow_aux hh hsmall
  have hesc := 𝒢.escape' hsmall
  have t := 𝒢.d_triangle (h ^ n) ((h * k) ^ n) (h ^ n * k ^ n)
  rw [𝒢.d_self_mul, 𝒢.d_comm ((h * k) ^ n)] at t
  rw [𝒢.d_mul_self, 𝒢.d_comm ((h * k) ^ n)]
  have h1 : (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) ≤ 𝒢.d (h ^ n) ((h * k) ^ n) := by
    have : (n : ℝ) * 𝒢.N k / 𝒢.C = 2 * ((n : ℝ) * 𝒢.N k / (2 * 𝒢.C)) := by
      field_simp
    linarith
  rwa [div_le_iff₀ (by positivity), mul_comm (𝒢.d _ _)] at h1
theorem d_pow_le_mul_d {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) :
    𝒢.d (g ^ n) (h ^ n) ≤ 2 * n * 𝒢.d g h := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hsmall := 𝒢.small_aux hg hh
  obtain ⟨k, rfl⟩ : ∃ k, g = h * k := ⟨h⁻¹ * g, by group⟩
  rw [inv_mul_cancel_left] at hsmall
  have haux := 𝒢.d_pow_aux hh hsmall
  have hkn := 𝒢.N_pow_le k n
  have t := 𝒢.d_triangle (h ^ n) (h ^ n * k ^ n) ((h * k) ^ n)
  rw [𝒢.d_self_mul] at t
  rw [𝒢.d_mul_self, 𝒢.d_comm]
  have hnk : 0 ≤ (n : ℝ) * 𝒢.N k := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg k)
  have h3 : (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) ≤ (n : ℝ) * 𝒢.N k := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith
theorem d_pow_pow_mul_pow_le {g h : G} {m n : ℕ}
    (hg : ((m : ℝ) * n) * 𝒢.N g ≤ (8 * 𝒢.C ^ 2)⁻¹) (hh : ((m : ℝ) * n) * 𝒢.N h ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    𝒢.d ((g ^ m * h ^ m) ^ n) ((g * h) ^ (m * n)) ≤
      4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hx := 𝒢.nonneg g
  have hy := 𝒢.nonneg h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 : (8 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have h84 : 2 * (8 * 𝒢.C ^ 2)⁻¹ = (4 * 𝒢.C ^ 2)⁻¹ := by field_simp; norm_num
  have hgm : (m : ℝ) * 𝒢.N g ≤ 𝒢.C⁻¹ :=
    le_trans (by nlinarith [mul_nonneg hm0 hx]) (hg.trans h8)
  have hhm : (m : ℝ) * 𝒢.N h ≤ 𝒢.C⁻¹ :=
    le_trans (by nlinarith [mul_nonneg hm0 hy]) (hh.trans h8)
  have hin := 𝒢.d_pow_mul_pow_le hgm hhm
  have ha : (n : ℝ) * 𝒢.N (g ^ m * h ^ m) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have := 𝒢.mul_le (g ^ m) (h ^ m)
    have := 𝒢.N_pow_le g m
    have := 𝒢.N_pow_le h m
    calc (n : ℝ) * 𝒢.N (g ^ m * h ^ m) ≤ n * (m * 𝒢.N g + m * 𝒢.N h) := by
          gcongr; linarith
      _ = (m * n) * 𝒢.N g + (m * n) * 𝒢.N h := by ring
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by linarith
  have hb : (n : ℝ) * 𝒢.N ((g * h) ^ m) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have := 𝒢.mul_le g h
    have := 𝒢.N_pow_le (g * h) m
    calc (n : ℝ) * 𝒢.N ((g * h) ^ m) ≤ n * (m * (𝒢.N g + 𝒢.N h)) := by
          gcongr; nlinarith
      _ = (m * n) * 𝒢.N g + (m * n) * 𝒢.N h := by ring
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by linarith
  have hout := 𝒢.d_pow_le_mul_d ha hb
  rw [pow_mul]
  calc 𝒢.d ((g ^ m * h ^ m) ^ n) (((g * h) ^ m) ^ n)
      ≤ 2 * n * 𝒢.d (g ^ m * h ^ m) ((g * h) ^ m) := hout
    _ ≤ 2 * n * (2 * 𝒢.C * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h) := by gcongr
    _ = 4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by ring
end GleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
section Extend
variable {Φ : ℝ → G} {T : ℝ}
omit [TopologicalSpace G] in
private theorem lh_zero (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t) : Φ 0 = 1 := by
  have h := hadd 0 0 (by simp [hT.le]) (by simp [hT.le]) (by simp [hT.le])
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm
omit [TopologicalSpace G] in
private theorem lh_pow (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {a : ℝ} (ha : |a| ≤ T) (k : ℕ) (hk : |(k : ℝ) * a| ≤ T) : Φ (k * a) = Φ a ^ k := by
  induction k with
  | zero => simpa using lh_zero hT hadd
  | succ k ih =>
    have hk' : |(k : ℝ) * a| ≤ T := by
      refine le_trans ?_ hk
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      gcongr; linarith
    rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ hk' ha (by simpa [add_mul] using hk), ih hk',
      pow_succ]
omit [TopologicalSpace G] in
private theorem lh_root (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {t : ℝ} {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') (ht : |t| ≤ m * T) (ht' : |t| ≤ m' * T) :
    Φ (t / m) ^ m = Φ (t / m') ^ m' := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have key : ∀ {p q : ℕ} (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q), |t| ≤ p * T →
      Φ (t / p) = Φ (t / (p * q)) ^ q := by
    intro p q hp hq htp
    have h1 : |t / p| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hp]; linarith
    have h2 : |t / (p * q)| ≤ T := by
      refine le_trans ?_ h1
      rw [abs_div, abs_div, Nat.abs_cast, abs_mul, Nat.abs_cast, Nat.abs_cast]
      apply div_le_div_of_nonneg_left (abs_nonneg t) hp
      have : (1 : ℝ) ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hq
        · exact_mod_cast h
      nlinarith
    have h3 : (q : ℝ) * (t / (p * q)) = t / p := by field_simp
    rw [← lh_pow hT hadd h2 q (by rwa [h3]), h3]
  rw [key hm0 hm0' ht, key hm0' hm0 ht', ← pow_mul, ← pow_mul, mul_comm (m : ℝ), mul_comm m']
omit [TopologicalSpace G] in
def extendFun (Φ : ℝ → G) (T : ℝ) (t : ℝ) : G :=
  Φ (t / (⌈|t| / T⌉₊ + 1 : ℕ)) ^ (⌈|t| / T⌉₊ + 1)
private theorem le_extend_index (hT : 0 < T) (t : ℝ) : |t| ≤ ((⌈|t| / T⌉₊ + 1 : ℕ) : ℝ) * T := by
  have := Nat.le_ceil (|t| / T)
  rw [div_le_iff₀ hT] at this
  push_cast
  nlinarith
omit [TopologicalSpace G] in
private theorem extendFun_eq (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : |t| ≤ m * T) : extendFun Φ T t = Φ (t / m) ^ m :=
  lh_root hT hadd (Nat.le_add_left 1 _) hm (le_extend_index hT t) ht
theorem exists_extend [ContinuousMul G] (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    (hc : ContinuousOn Φ (Set.Icc (-T) T)) : ∃ X : OneParam G, Set.EqOn X Φ (Set.Icc (-T) T) := by
  have hmap : ∀ s t, extendFun Φ T (s + t) = extendFun Φ T s * extendFun Φ T t := by
    intro s t
    set m : ℕ := ⌈(|s| + |t|) / T⌉₊ + 1 with hm_def
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hst : |s| + |t| ≤ m * T := by
      have := Nat.le_ceil ((|s| + |t|) / T)
      rw [div_le_iff₀ hT] at this
      rw [hm_def]; push_cast; nlinarith
    have hs : |s| ≤ m * T := by linarith [abs_nonneg t]
    have ht : |t| ≤ m * T := by linarith [abs_nonneg s]
    have hst' : |s + t| ≤ m * T := (abs_add_le s t).trans hst
    have hsm : |s / m| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have htm : |t / m| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have hstm : |s / m + t / m| ≤ T := by
      rw [← add_div, abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have hcomm : Commute (Φ (s / m)) (Φ (t / m)) := by
      rw [Commute, SemiconjBy, ← hadd _ _ hsm htm hstm, ← hadd _ _ htm hsm (by rwa [add_comm]),
        add_comm]
    rw [extendFun_eq hT hadd hm1 hst', extendFun_eq hT hadd hm1 hs, extendFun_eq hT hadd hm1 ht,
      add_div, hadd _ _ hsm htm hstm, hcomm.mul_pow]
  have hcont : Continuous (extendFun Φ T) := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    set k : ℕ := ⌈|t₀| / T⌉₊ + 1 with hk_def
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have ht₀ : |t₀| < k * T := by
      have := Nat.le_ceil (|t₀| / T)
      rw [div_le_iff₀ hT] at this
      rw [hk_def]; push_cast; nlinarith
    have hev : ∀ᶠ t in 𝓝 t₀, extendFun Φ T t = Φ (t / k) ^ k := by
      have hopen : IsOpen {t : ℝ | |t| < k * T} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds ht₀] with t ht
      exact extendFun_eq hT hadd hk1 ht.le
    have hin : t₀ / k ∈ Set.Ioo (-T) T := by
      rw [Set.mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hk0]; linarith
    have hΦ : ContinuousAt Φ (t₀ / k) :=
      hc.continuousAt (Icc_mem_nhds hin.1 hin.2)
    have hdiv : ContinuousAt (fun t : ℝ => t / k) t₀ := (continuous_id.div_const _).continuousAt
    exact ((ContinuousAt.comp (g := Φ) (f := fun t : ℝ => t / (k : ℝ)) (x := t₀) hΦ hdiv).pow
      k).congr (hev.mono fun _ h => h.symm)
  refine ⟨⟨extendFun Φ T, hmap, hcont⟩, fun t ht => ?_⟩
  have ht' : |t| ≤ ((1 : ℕ) : ℝ) * T := by rw [Nat.cast_one, one_mul, abs_le]; exact ht
  simp only [coe_mk]
  rw [extendFun_eq hT hadd le_rfl ht']
  simp
end Extend
end OneParam
namespace WeakGleasonNorm
variable (𝒩 : WeakGleasonNorm G)
theorem oneParam_lipschitz (X : OneParam G) :
    ∃ T > 0, ∃ L ≥ 0, ∀ t, |t| ≤ T → 𝒩.N (X t) ≤ L * |t| := by
  set δ : ℝ := (2 * 𝒩.C ^ 2)⁻¹ with hδ_def
  have hC := 𝒩.C_pos
  have hδ : 0 < δ := by positivity
  have hcont : Continuous fun t => 𝒩.N (X t) := 𝒩.continuous.comp X.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt δ hδ
  refine ⟨ρ / 2, half_pos hρ, 2 * 𝒩.C * δ / (ρ / 2), by positivity, fun t ht => ?_⟩
  have hsmall : ∀ s : ℝ, |s| ≤ ρ / 2 → 𝒩.N (X s) ≤ δ := fun s hs => by
    have := hball (x := s) (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq, OneParam.map_zero, 𝒩.N_one, sub_zero, abs_of_nonneg (𝒩.nonneg _)] at this
    exact this.le
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hta : 0 < |t| := abs_pos.2 ht0
  set n : ℕ := ⌊(ρ / 2) / |t|⌋₊ with hn_def
  have hn1 : 1 ≤ n := by
    rw [hn_def, Nat.one_le_floor_iff, le_div_iff₀ hta]; linarith
  have hnt : (n : ℝ) * |t| ≤ ρ / 2 := by
    have := Nat.floor_le (div_nonneg (half_pos hρ).le hta.le : 0 ≤ (ρ / 2) / |t|)
    rw [← hn_def, le_div_iff₀ hta] at this; exact this
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (X t ^ k) ≤ δ := fun k _ hk => by
    rw [← OneParam.map_natCast_mul]
    refine hsmall _ ?_
    rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hnt
  have hesc := 𝒩.N_le_of_pow_le le_rfl hn1 hx
  have hlt : (ρ / 2) / |t| < n + 1 := Nat.lt_floor_add_one _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hta] at hlt
  refine hesc.trans ?_
  rw [div_le_iff₀ hn0]
  have hCδ : 0 ≤ 𝒩.C * δ := by positivity
  have key : ρ / 2 ≤ 2 * |t| * n := by nlinarith
  calc 𝒩.C * δ = 𝒩.C * δ / (ρ / 2) * (ρ / 2) := by field_simp
    _ ≤ 𝒩.C * δ / (ρ / 2) * (2 * |t| * n) := by gcongr
    _ = 2 * 𝒩.C * δ / (ρ / 2) * |t| * n := by ring
theorem _root_.HSFormal.GY.exists_tendsto_ultrafilter_of_isCompact {X : Type*}
    [TopologicalSpace X] {ι : Type*} (𝒰 : Ultrafilter ι) {K : Set X} (hK : IsCompact K)
    {f : ι → X} (hf : ∀ᶠ i in (𝒰 : Filter ι), f i ∈ K) :
    ∃ y ∈ K, Tendsto f 𝒰 (𝓝 y) := by
  obtain ⟨y, hyK, hy⟩ := hK.ultrafilter_le_nhds (𝒰.map f)
    (by rw [Ultrafilter.coe_map, Filter.le_principal_iff]; exact hf)
  exact ⟨y, hyK, by rwa [Ultrafilter.coe_map] at hy⟩
private theorem N_zpow_le_of_natAbs_le {x : G} {M : ℕ} {δ : ℝ}
    (hx : ∀ j ≤ M, 𝒩.N (x ^ j) ≤ δ) {j : ℤ} (hj : j.natAbs ≤ M) : 𝒩.N (x ^ j) ≤ δ := by
  rcases Int.natAbs_eq j with h | h
  · rw [h, zpow_natCast]; exact hx _ hj
  · rw [h, zpow_neg, zpow_natCast, 𝒩.N_inv]; exact hx _ hj
private theorem natAbs_floor_mul_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (M : ℕ) :
    (⌊t * M⌋).natAbs ≤ M := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : -(M : ℝ) ≤ t * M := by nlinarith [ht.1]
  have h2 : t * M ≤ (M : ℝ) := by nlinarith [ht.2]
  have h3 : -(M : ℤ) ≤ ⌊t * M⌋ := Int.le_floor.2 (by push_cast; exact h1)
  have h4 : ⌊t * M⌋ ≤ (M : ℤ) := by
    have := Int.floor_le (t * M)
    exact_mod_cast this.trans h2
  omega
private theorem abs_floor_sub_floor_le (a b : ℝ) : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ |a - b| + 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  push_cast
  rw [abs_le]
  constructor
  · have : -(|a - b|) ≤ a - b := neg_abs_le _
    linarith
  · have : a - b ≤ |a - b| := le_abs_self _
    linarith
private theorem floor_add_sub_mem (a b : ℝ) :
    ⌊a + b⌋ - ⌊a⌋ - ⌊b⌋ = 0 ∨ ⌊a + b⌋ - ⌊a⌋ - ⌊b⌋ = 1 := by
  have h1 : ⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋ := Int.le_floor_add a b
  have h2 : ⌊a + b⌋ ≤ ⌊a⌋ + ⌊b⌋ + 1 := by
    have ha' := Int.lt_floor_add_one a
    have hb' := Int.lt_floor_add_one b
    have hab := Int.floor_le (a + b)
    have : (⌊a + b⌋ : ℝ) < ⌊a⌋ + ⌊b⌋ + 2 := by linarith
    have : ⌊a + b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by exact_mod_cast this
    omega
  omega
theorem exists_ultralimit [IsTopologicalGroup G] [T2Space G] {ι : Type*} (𝒰 : Ultrafilter ι)
    (x : ι → G) (M : ι → ℕ) {δ : ℝ} (hM : Tendsto M 𝒰 atTop) (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ δ}) (hx : ∀ i, ∀ j ≤ M i, 𝒩.N (x i ^ j) ≤ δ) :
    ∃ X : OneParam G,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun i => x i ^ ⌊t * M i⌋) 𝒰 (𝓝 (X t))) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, 𝒩.N (X t) ≤ 𝒩.C * δ * |t| := by
  have hC := 𝒩.C_pos
  obtain ⟨i₀⟩ : Nonempty ι := (𝒰 : Filter ι).nonempty_of_neBot
  have hδ0 : 0 ≤ δ := by simpa using hx i₀ 0 (Nat.zero_le _)
  set f : ℝ → ι → G := fun t i => x i ^ ⌊t * M i⌋ with hf_def
  have hM1 : ∀ᶠ i in (𝒰 : Filter ι), 1 ≤ M i := hM.eventually (eventually_ge_atTop 1)
  have hxi : ∀ᶠ i in (𝒰 : Filter ι), 𝒩.N (x i) ≤ 𝒩.C * δ / M i := by
    filter_upwards [hM1] with i hi
    exact 𝒩.N_le_of_pow_le hδ hi fun k _ hk => hx i k hk
  have hMr : Tendsto (fun i => (M i : ℝ)) 𝒰 atTop := tendsto_natCast_atTop_atTop.comp hM
  have hε : Tendsto (fun i => 𝒩.C * δ / M i) 𝒰 (𝓝 0) := hMr.const_div_atTop _
  have hx1 : Tendsto x 𝒰 (𝓝 1) := by
    rw [𝒩.tendsto_nhds_one_iff]
    refine squeeze_zero' (Eventually.of_forall fun i => 𝒩.nonneg _) hxi hε
  have hmemK : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, f t i ∈ {g | 𝒩.N g ≤ δ} := fun t ht i =>
    𝒩.N_zpow_le_of_natAbs_le (hx i) (natAbs_floor_mul_le ht (M i))
  have hex : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ y, Tendsto (f t) 𝒰 (𝓝 y) := fun t ht => by
    obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_isCompact 𝒰 hK
      (Eventually.of_forall (hmemK t ht))
    exact ⟨y, hy⟩
  set Φ : ℝ → G := fun t => @limUnder _ _ _ ⟨1⟩ (𝒰 : Filter ι) (f t) with hΦ_def
  have hlim : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Tendsto (f t) 𝒰 (𝓝 (Φ t)) := fun t ht => by
    obtain ⟨y, hy⟩ := hex t ht
    rw [hΦ_def]; simp only; rw [hy.limUnder_eq]; exact hy
  have hΦ0 : Φ 0 = 1 := by
    have : Tendsto (f 0) 𝒰 (𝓝 1) := by simp [hf_def]
    exact tendsto_nhds_unique (hlim 0 ⟨by norm_num, by norm_num⟩) this
  have hlip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      𝒩.N ((Φ s)⁻¹ * Φ t) ≤ 𝒩.C * δ * |t - s| := by
    intro s hs t ht
    have hT : Tendsto (fun i => 𝒩.N ((f s i)⁻¹ * f t i)) 𝒰 (𝓝 (𝒩.N ((Φ s)⁻¹ * Φ t))) :=
      (𝒩.continuous.tendsto _).comp ((hlim s hs).inv.mul (hlim t ht))
    have hB : Tendsto (fun i => 𝒩.C * δ * |t - s| + 𝒩.C * δ / M i) 𝒰
        (𝓝 (𝒩.C * δ * |t - s| + 0)) := tendsto_const_nhds.add hε
    rw [add_zero] at hB
    refine le_of_tendsto_of_tendsto hT hB ?_
    filter_upwards [hxi, hM1] with i hi hi1
    have hMi : (0 : ℝ) < M i := by exact_mod_cast hi1
    have e : (f s i)⁻¹ * f t i = x i ^ (⌊t * M i⌋ - ⌊s * M i⌋) := by
      simp only [hf_def]; rw [← zpow_neg, ← zpow_add, neg_add_eq_sub]
    rw [e]
    refine (𝒩.N_zpow_le _ _).trans ?_
    have h1 := abs_floor_sub_floor_le (t * M i) (s * M i)
    rw [← sub_mul, abs_mul, Nat.abs_cast] at h1
    calc |((⌊t * M i⌋ - ⌊s * M i⌋ : ℤ) : ℝ)| * 𝒩.N (x i)
        ≤ (|t - s| * M i + 1) * (𝒩.C * δ / M i) := by
          gcongr
          exact 𝒩.nonneg _
      _ = 𝒩.C * δ * |t - s| + 𝒩.C * δ / M i := by field_simp
  have hadd : ∀ s t, |s| ≤ 1 → |t| ≤ 1 → |s + t| ≤ 1 → Φ (s + t) = Φ s * Φ t := by
    intro s t hs ht hst
    replace hs : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hs
    replace ht : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ht
    replace hst : s + t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hst
    have he : ∀ i, f (s + t) i = f s i * f t i * x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ -
        ⌊t * M i⌋) := fun i => by
      simp only [hf_def, add_mul]
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have hsmall : Tendsto (fun i => x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ - ⌊t * M i⌋)) 𝒰
        (𝓝 1) := by
      have hNx : Tendsto (fun i => 𝒩.N (x i)) 𝒰 (𝓝 0) := 𝒩.tendsto_nhds_one_iff.1 hx1
      rw [𝒩.tendsto_nhds_one_iff]
      refine squeeze_zero (fun i => 𝒩.nonneg _) (fun i => ?_) hNx
      rcases floor_add_sub_mem (s * M i) (t * M i) with h | h
      · rw [h, zpow_zero, 𝒩.N_one]; exact 𝒩.nonneg _
      · rw [h, zpow_one]
    have h1 : Tendsto (f (s + t)) 𝒰 (𝓝 (Φ s * Φ t * 1)) := by
      have hfun : f (s + t) = fun i => f s i * f t i * x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ -
          ⌊t * M i⌋) := funext he
      rw [hfun]
      exact ((hlim s hs).mul (hlim t ht)).mul hsmall
    rw [mul_one] at h1
    exact tendsto_nhds_unique (hlim (s + t) hst) h1
  have hcont : ContinuousOn Φ (Set.Icc (-1) 1) := by
    intro s hs
    have h1 : Tendsto (fun t => (Φ s)⁻¹ * Φ t) (𝓝[Set.Icc (-1) 1] s) (𝓝 1) := by
      rw [𝒩.tendsto_nhds_one_iff]
      have hz : Tendsto (fun t => 𝒩.C * δ * |t - s|) (𝓝[Set.Icc (-1) 1] s) (𝓝 0) := by
        have : Tendsto (fun t => 𝒩.C * δ * |t - s|) (𝓝 s) (𝓝 (𝒩.C * δ * |s - s|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul _).tendsto s
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun t => 𝒩.nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hlip s hs t ht
    have h2 := (tendsto_const_nhds (x := Φ s)).mul h1
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  obtain ⟨X, hX⟩ := OneParam.exists_extend one_pos hadd hcont
  refine ⟨X, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hX ht]; exact hlim t ht
  · rw [hX ht]
    simpa [hΦ0] using hlip 0 ⟨by norm_num, by norm_num⟩ t ht
theorem exists_ultralimit_oneParam [IsTopologicalGroup G] [T2Space G] {ι : Type*}
    (𝒰 : Ultrafilter ι) (X : ι → OneParam G) {T L : ℝ} (hT : 0 < T)
    (hK : IsCompact {g | 𝒩.N g ≤ L * T}) (hX : ∀ i t, |t| ≤ T → 𝒩.N (X i t) ≤ L * |t|) :
    ∃ Y : OneParam G, (∀ t ∈ Set.Icc (-T) T, Tendsto (fun i => X i t) 𝒰 (𝓝 (Y t))) ∧
      ∀ t ∈ Set.Icc (-T) T, 𝒩.N (Y t) ≤ L * |t| := by
  obtain ⟨i₀⟩ : Nonempty ι := (𝒰 : Filter ι).nonempty_of_neBot
  have hL : 0 ≤ L := by
    have h := hX i₀ T (by rw [abs_of_pos hT])
    rw [abs_of_pos hT] at h
    exact nonneg_of_mul_nonneg_left ((𝒩.nonneg _).trans h) hT
  have hex : ∀ t ∈ Set.Icc (-T) T, ∃ y, Tendsto (fun i => X i t) 𝒰 (𝓝 y) := fun t ht => by
    have ht' : |t| ≤ T := abs_le.2 ht
    obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_isCompact 𝒰 hK
      (Eventually.of_forall fun i => show 𝒩.N (X i t) ≤ L * T from
        (hX i t ht').trans (by gcongr))
    exact ⟨y, hy⟩
  set Φ : ℝ → G := fun t => @limUnder _ _ _ ⟨1⟩ (𝒰 : Filter ι) (fun i => X i t) with hΦ_def
  have hlim : ∀ t ∈ Set.Icc (-T) T, Tendsto (fun i => X i t) 𝒰 (𝓝 (Φ t)) := fun t ht => by
    obtain ⟨y, hy⟩ := hex t ht
    rw [hΦ_def]; simp only; rw [hy.limUnder_eq]; exact hy
  have hbound : ∀ t ∈ Set.Icc (-T) T, 𝒩.N (Φ t) ≤ L * |t| := fun t ht =>
    le_of_tendsto ((𝒩.continuous.tendsto _).comp (hlim t ht))
      (Eventually.of_forall fun i => hX i t (abs_le.2 ht))
  have hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t := by
    intro s t hs ht hst
    rw [abs_le] at hs ht hst
    have h1 : Tendsto (fun i => X i (s + t)) 𝒰 (𝓝 (Φ s * Φ t)) := by
      simp only [OneParam.map_add]; exact (hlim s hs).mul (hlim t ht)
    exact tendsto_nhds_unique (hlim (s + t) hst) h1
  have hcont : ContinuousOn Φ (Set.Icc (-T) T) := by
    intro s hs
    have hdiff : ∀ t ∈ Set.Icc (-T) T, |t - s| ≤ T → 𝒩.N ((Φ s)⁻¹ * Φ t) ≤ L * |t - s| := by
      intro t ht hts
      have hT' : Tendsto (fun i => 𝒩.N ((X i s)⁻¹ * X i t)) 𝒰 (𝓝 (𝒩.N ((Φ s)⁻¹ * Φ t))) :=
        (𝒩.continuous.tendsto _).comp ((hlim s hs).inv.mul (hlim t ht))
      refine le_of_tendsto hT' (Eventually.of_forall fun i => ?_)
      rw [← OneParam.map_neg, ← OneParam.map_add, neg_add_eq_sub]
      exact hX i _ hts
    have h1 : Tendsto (fun t => (Φ s)⁻¹ * Φ t) (𝓝[Set.Icc (-T) T] s) (𝓝 1) := by
      rw [𝒩.tendsto_nhds_one_iff]
      have hz : Tendsto (fun t => L * |t - s|) (𝓝[Set.Icc (-T) T] s) (𝓝 0) := by
        have : Tendsto (fun t => L * |t - s|) (𝓝 s) (𝓝 (L * |s - s|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul _).tendsto s
        simpa using this.mono_left nhdsWithin_le_nhds
      have hnear : ∀ᶠ t in 𝓝[Set.Icc (-T) T] s, |t - s| ≤ T := by
        have : ∀ᶠ t in 𝓝 s, |t - s| < T := by
          have hc : Continuous fun t : ℝ => |t - s| := (continuous_id.sub continuous_const).abs
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hT))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
      refine squeeze_zero' (Eventually.of_forall fun t => 𝒩.nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin, hnear] with t ht hts
      exact hdiff t ht hts
    have h2 := (tendsto_const_nhds (x := Φ s)).mul h1
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  obtain ⟨Y, hY⟩ := OneParam.exists_extend hT hadd hcont
  exact ⟨Y, fun t ht => by rw [hY ht]; exact hlim t ht,
    fun t ht => by rw [hY ht]; exact hbound t ht⟩
end WeakGleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
def one : OneParam G where
  toFun _ := 1
  map_add' _ _ := (mul_one 1).symm
  continuous' := continuous_const
@[simp] theorem one_apply (t : ℝ) : (one : OneParam G) t = 1 := rfl
def rescale (c : ℝ) (X : OneParam G) : OneParam G where
  toFun t := X (c * t)
  map_add' s t := by rw [mul_add, map_add]
  continuous' := X.continuous.comp (continuous_const.mul continuous_id)
@[simp] theorem rescale_apply (c : ℝ) (X : OneParam G) (t : ℝ) : rescale c X t = X (c * t) := rfl
def conj [ContinuousMul G] (g : G) (X : OneParam G) : OneParam G where
  toFun t := g * X t * g⁻¹
  map_add' s t := by rw [map_add]; group
  continuous' := (continuous_const.mul X.continuous).mul continuous_const
@[simp] theorem conj_apply [ContinuousMul G] (g : G) (X : OneParam G) (t : ℝ) :
    conj g X t = g * X t * g⁻¹ := rfl
def trotterSeq (X Y : OneParam G) (n : ℕ) (t : ℝ) : G := (X (t / n) * Y (t / n)) ^ n
theorem trotterSeq_def (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq X Y n t = (X (t / n) * Y (t / n)) ^ n := rfl
@[simp] theorem trotterSeq_one (X Y : OneParam G) (t : ℝ) : trotterSeq X Y 1 t = X t * Y t := by
  simp [trotterSeq]
@[simp] theorem trotterSeq_zero_time (X Y : OneParam G) (n : ℕ) : trotterSeq X Y n 0 = 1 := by
  simp [trotterSeq]
theorem trotterSeq_mul (X Y : OneParam G) (k n : ℕ) (t : ℝ) :
    trotterSeq X Y (k * n) t = trotterSeq X Y n (t / k) ^ k := by
  simp only [trotterSeq, ← pow_mul, Nat.cast_mul, div_div]
  rw [mul_comm n k]
theorem trotterSeq_rescale (c : ℝ) (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq (rescale c X) (rescale c Y) n t = trotterSeq X Y n (c * t) := by
  simp only [trotterSeq, rescale_apply, mul_div_assoc]
theorem trotterSeq_neg (X Y : OneParam G) (n : ℕ) (u : ℝ) :
    trotterSeq X Y n (-u) = ((X (u / n))⁻¹ * trotterSeq X Y n u * X (u / n))⁻¹ := by
  rw [trotterSeq_def, trotterSeq_def, neg_div, OneParam.map_neg, OneParam.map_neg]
  have h := conj_pow (a := (X (u / n))⁻¹) (b := X (u / n) * Y (u / n)) (i := n)
  rw [inv_inv] at h
  rw [← h, show (X (u / n))⁻¹ * (X (u / n) * Y (u / n)) * X (u / n) = Y (u / n) * X (u / n) by
    group, ← inv_pow, mul_inv_rev]
theorem continuous_trotterSeq [ContinuousMul G] (X Y : OneParam G) (n : ℕ) :
    Continuous (trotterSeq X Y n) :=
  ((X.continuous.comp (continuous_id.div_const _)).mul
    (Y.continuous.comp (continuous_id.div_const _))).pow n
def IsTrotterSum (X Y Z : OneParam G) : Prop :=
  ∃ T > 0, ∀ t ∈ Set.Icc (-T) T, Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t))
theorem IsTrotterSum.unique [T2Space G] {X Y Z Z' : OneParam G} (h : IsTrotterSum X Y Z)
    (h' : IsTrotterSum X Y Z') : Z = Z' := by
  obtain ⟨T, hT, hZ⟩ := h
  obtain ⟨T', hT', hZ'⟩ := h'
  refine ext_of_eqOn (lt_min hT hT') fun t ht => ?_
  have h1 : t ∈ Set.Icc (-T) T :=
    ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1, ht.2.trans (min_le_left _ _)⟩
  have h2 : t ∈ Set.Icc (-T') T' :=
    ⟨le_trans (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans (min_le_right _ _)⟩
  exact tendsto_nhds_unique (hZ t h1) (hZ' t h2)
def add (X Y : OneParam G) : OneParam G := by
  classical
  exact if h : ∃ Z, IsTrotterSum X Y Z then h.choose else X
theorem isTrotterSum_add {X Y : OneParam G} (h : ∃ Z, IsTrotterSum X Y Z) :
    IsTrotterSum X Y (add X Y) := by
  classical
  simp only [add, h, ↓reduceDIte]
  exact h.choose_spec
theorem add_eq_of_isTrotterSum [T2Space G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) :
    add X Y = Z :=
  (isTrotterSum_add ⟨Z, h⟩).unique h
theorem IsTrotterSum.rescale {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) {c : ℝ} (hc : c ≠ 0) :
    IsTrotterSum (rescale c X) (rescale c Y) (rescale c Z) := by
  obtain ⟨T, hT, hZ⟩ := h
  have hc' : 0 < |c| := abs_pos.2 hc
  refine ⟨T / |c|, div_pos hT hc', fun t ht => ?_⟩
  have hct : c * t ∈ Set.Icc (-T) T := by
    rw [Set.mem_Icc, ← abs_le] at ht ⊢
    rw [abs_mul]
    rwa [le_div_iff₀ hc', mul_comm] at ht
  simpa only [trotterSeq_rescale, rescale_apply] using hZ _ hct
end OneParam
namespace GleasonNorm
open OneParam
variable (𝒢 : GleasonNorm G)
private theorem inv8_le_inv : (8 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := by
  have := 𝒢.one_le_C
  exact inv_anti₀ 𝒢.C_pos (by nlinarith)
private theorem two_mul_inv8 : 2 * (8 * 𝒢.C ^ 2)⁻¹ = (4 * 𝒢.C ^ 2)⁻¹ := by
  have := 𝒢.C_pos
  field_simp
  norm_num
variable {X Y : OneParam G} {T L : ℝ}
theorem d_trotterSeq_mul_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝒢.d (trotterSeq X Y n t) (trotterSeq X Y (n * m) t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := 𝒢.C_pos
  set s : ℝ := t / ((n * m : ℕ) : ℝ) with hs_def
  have hs_eq : s = t / (n * m) := by rw [hs_def]; push_cast; ring
  have habs : |s| = |t| / (n * m) := by rw [hs_eq, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
  have hsT : |s| ≤ T := by
    rw [habs]; exact (div_le_self (abs_nonneg t) (by nlinarith)).trans ht
  have hg := hX s hsT
  have hh := hY s hsT
  rw [habs] at hg hh
  have hLt : L * |t| ≤ (8 * 𝒢.C ^ 2)⁻¹ := le_trans (by gcongr) hLT
  have hmn : (m : ℝ) * n * (L * (|t| / (n * m))) = L * |t| := by field_simp
  have hg' : ((m : ℝ) * n) * 𝒢.N (X s) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    calc ((m : ℝ) * n) * 𝒢.N (X s) ≤ (m * n) * (L * (|t| / (n * m))) := by gcongr
      _ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [hmn]; exact hLt
  have hh' : ((m : ℝ) * n) * 𝒢.N (Y s) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    calc ((m : ℝ) * n) * 𝒢.N (Y s) ≤ (m * n) * (L * (|t| / (n * m))) := by gcongr
      _ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [hmn]; exact hLt
  have key := 𝒢.d_pow_pow_mul_pow_le hg' hh'
  have e1 : X s ^ m = X (t / n) := by
    rw [← map_natCast_mul, hs_eq]; congr 1; field_simp
  have e2 : Y s ^ m = Y (t / n) := by
    rw [← map_natCast_mul, hs_eq]; congr 1; field_simp
  have e3 : (X s * Y s) ^ (m * n) = trotterSeq X Y (n * m) t := by
    rw [trotterSeq, mul_comm m n]
  rw [e1, e2, e3] at key
  refine key.trans ?_
  have hX0 := 𝒢.nonneg (X s)
  have hY0 := 𝒢.nonneg (Y s)
  calc 4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N (X s) * 𝒢.N (Y s)
      ≤ 4 * 𝒢.C * n * (m : ℝ) ^ 2 * (L * (|t| / (n * m))) * (L * (|t| / (n * m))) := by
        gcongr
    _ = 4 * 𝒢.C * L ^ 2 * |t| ^ 2 / n := by field_simp
    _ = 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [sq_abs]
theorem d_trotterSeq_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝒢.d (trotterSeq X Y n t) (trotterSeq X Y m t) ≤
      4 * 𝒢.C * L ^ 2 * t ^ 2 / n + 4 * 𝒢.C * L ^ 2 * t ^ 2 / m := by
  have h1 := 𝒢.d_trotterSeq_mul_le hL hX hY hLT ht hn hm
  have h2 := 𝒢.d_trotterSeq_mul_le hL hX hY hLT ht hm hn
  rw [mul_comm m n, 𝒢.d_comm] at h2
  linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (n * m) t) (trotterSeq X Y m t)]
theorem d_trotterSeq_time_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {p : ℕ}
    (hp : 1 ≤ p) {u u' : ℝ} (hu : |u| ≤ T) (hu' : |u'| ≤ T) (huu : |u - u'| ≤ T) :
    𝒢.d (trotterSeq X Y p u) (trotterSeq X Y p u') ≤ 6 * L * |u - u'| := by
  have hC := 𝒢.C_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h8 := 𝒢.inv8_le_inv
  set a := X (u / p)
  set b := Y (u / p)
  set a' := X (u' / p)
  set b' := Y (u' / p)
  have hsmall : ∀ w : ℝ, |w| ≤ T → |w / p| ≤ T ∧ |w / p| = |w| / p := fun w hw => by
    rw [abs_div, Nat.abs_cast]; exact ⟨(div_le_self (abs_nonneg w) hp1).trans hw, rfl⟩
  have hdiff : ∀ Z : OneParam G, (∀ s, |s| ≤ T → 𝒢.N (Z s) ≤ L * |s|) →
      𝒢.d (Z (u / p)) (Z (u' / p)) ≤ L * |u - u'| / p := fun Z hZ => by
    have e : (Z (u / p))⁻¹ * Z (u' / p) = Z ((u' - u) / p) := by
      rw [← OneParam.map_neg, ← OneParam.map_add]; congr 1; ring
    rw [WeakGleasonNorm.d_def, e]
    have hw : |u' - u| ≤ T := by rwa [abs_sub_comm]
    obtain ⟨h1, h2⟩ := hsmall _ hw
    refine (hZ _ h1).trans (le_of_eq ?_)
    rw [h2, abs_sub_comm]; ring
  have hda := hdiff X hX
  have hdb := hdiff Y hY
  have hLuu : L * |u - u'| / p ≤ L * T := by
    rw [div_le_iff₀ hp0]
    calc L * |u - u'| ≤ L * T := by gcongr
      _ ≤ L * T * p := le_mul_of_one_le_right (mul_nonneg hL ((abs_nonneg u).trans hu)) hp1
  have hb : 𝒢.N b ≤ L * (|u| / p) := by
    have := hY _ (hsmall u hu).1; rwa [(hsmall u hu).2] at this
  have hbC : 𝒢.N b ≤ 𝒢.C⁻¹ := by
    refine hb.trans (le_trans ?_ (hLT.trans h8))
    gcongr
    exact (div_le_self (abs_nonneg u) hp1).trans hu
  have hdaC : 𝒢.d a a' ≤ 𝒢.C⁻¹ := hda.trans (hLuu.trans (hLT.trans h8))
  have hstep1 := 𝒢.d_mul_right_le hdaC hbC
  have hCb : 1 + 𝒢.C * 𝒢.N b ≤ 2 := by
    have : 𝒢.C * 𝒢.N b ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
    rw [mul_inv_cancel₀ hC.ne'] at this; linarith
  have hstep2 : 𝒢.d (a' * b) (a' * b') = 𝒢.d b b' := 𝒢.d_mul_left _ _ _
  have hprod : 𝒢.d (a * b) (a' * b') ≤ 3 * (L * |u - u'| / p) := by
    have t1 := 𝒢.d_triangle (a * b) (a' * b) (a' * b')
    have : (1 + 𝒢.C * 𝒢.N b) * 𝒢.d a a' ≤ 2 * (L * |u - u'| / p) := by
      have := 𝒢.d_nonneg a a'
      calc (1 + 𝒢.C * 𝒢.N b) * 𝒢.d a a' ≤ 2 * 𝒢.d a a' := by gcongr
        _ ≤ 2 * (L * |u - u'| / p) := by gcongr
    linarith
  have hNab : ∀ w : ℝ, |w| ≤ T → (p : ℝ) * 𝒢.N (X (w / p) * Y (w / p)) ≤ (4 * 𝒢.C ^ 2)⁻¹ :=
    fun w hw => by
      obtain ⟨h1, h2⟩ := hsmall w hw
      have hx := hX _ h1
      have hy := hY _ h1
      rw [h2] at hx hy
      have hm := 𝒢.mul_le (X (w / p)) (Y (w / p))
      calc (p : ℝ) * 𝒢.N (X (w / p) * Y (w / p)) ≤ p * (L * (|w| / p) + L * (|w| / p)) := by
            gcongr; linarith
        _ = 2 * (L * |w|) := by field_simp; ring
        _ ≤ 2 * (L * T) := by gcongr
        _ ≤ 2 * (8 * 𝒢.C ^ 2)⁻¹ := by gcongr
        _ = (4 * 𝒢.C ^ 2)⁻¹ := 𝒢.two_mul_inv8
  have hout := 𝒢.d_pow_le_mul_d (hNab u hu) (hNab u' hu')
  rw [trotterSeq_def, trotterSeq_def]
  calc 𝒢.d ((a * b) ^ p) ((a' * b') ^ p) ≤ 2 * p * 𝒢.d (a * b) (a' * b') := hout
    _ ≤ 2 * p * (3 * (L * |u - u'| / p)) := by gcongr
    _ = 6 * L * |u - u'| := by field_simp; ring
theorem tendsto_of_tendsto_d [IsTopologicalGroup G] {ι : Type*} {l : Filter ι} {a b : ι → G}
    {z : G} (ha : Tendsto a l (𝓝 z)) (hd : Tendsto (fun i => 𝒢.d (a i) (b i)) l (𝓝 0)) :
    Tendsto b l (𝓝 z) := by
  have h1 : Tendsto (fun i => (a i)⁻¹ * b i) l (𝓝 1) := 𝒢.tendsto_nhds_one_iff.2 hd
  simpa using ha.mul h1
theorem continuous_d_left [IsTopologicalGroup G] (y : G) : Continuous fun x => 𝒢.d x y :=
  𝒢.continuous.comp (continuous_inv.mul continuous_const)
theorem continuous_d_right [IsTopologicalGroup G] (x : G) : Continuous fun y => 𝒢.d x y :=
  𝒢.continuous.comp (continuous_const.mul continuous_id)
theorem N_oneParam_le_of_le {X : OneParam G} {T δ : ℝ} (hT : 0 < T)
    (hδ : δ ≤ (2 * 𝒢.C ^ 2)⁻¹) (hX : ∀ t, |t| ≤ T → 𝒢.N (X t) ≤ δ) :
    ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ 2 * 𝒢.C * δ / T * |s| := by
  have hC := 𝒢.C_pos
  have hδ0 : 0 ≤ δ := by simpa using hX 0 (by simp [hT.le])
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hsa : 0 < |s| := abs_pos.2 hs0
  set n : ℕ := ⌊T / |s|⌋₊ with hn_def
  have hn1 : 1 ≤ n := by rw [hn_def, Nat.one_le_floor_iff, le_div_iff₀ hsa]; linarith
  have hns : (n : ℝ) * |s| ≤ T := by
    have := Nat.floor_le (div_nonneg hT.le hsa.le : 0 ≤ T / |s|)
    rw [← hn_def, le_div_iff₀ hsa] at this; exact this
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒢.N (X s ^ k) ≤ δ := fun k _ hk => by
    rw [← OneParam.map_natCast_mul]
    refine hX _ ?_
    rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hns
  have hesc := 𝒢.N_le_of_pow_le hδ hn1 hx
  have hlt : T / |s| < n + 1 := Nat.lt_floor_add_one _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hsa] at hlt
  refine hesc.trans ?_
  rw [div_le_iff₀ hn0]
  have key : T ≤ 2 * |s| * n := by nlinarith
  have hCδ : 0 ≤ 𝒢.C * δ := by positivity
  calc 𝒢.C * δ = 𝒢.C * δ / T * T := by field_simp
    _ ≤ 𝒢.C * δ / T * (2 * |s| * n) := by gcongr
    _ = 2 * 𝒢.C * δ / T * |s| * n := by ring
theorem exists_trotter_of_small [IsTopologicalGroup G] [T2Space G] {X Y : OneParam G} {L : ℝ}
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ 1 → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ 1 → 𝒢.N (Y s) ≤ L * |s|) (hL8 : 2 * L ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒢.N g ≤ 2 * L}) :
    ∃ Z : OneParam G, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t)) := by
  have hC := 𝒢.C_pos
  have hLT : L * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by linarith
  set v : ℕ → G := fun N => X (1 / N) * Y (1 / N) with hv
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hM : Tendsto (fun N : ℕ => N) (𝒰 : Filter ℕ) atTop :=
    (hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le
  have hδ : 2 * L ≤ (2 * 𝒢.C ^ 2)⁻¹ :=
    hL8.trans (inv_anti₀ (by positivity) (by nlinarith))
  have hx : ∀ N : ℕ, ∀ j ≤ N, 𝒢.N (v N ^ j) ≤ 2 * L := by
    intro N j hj
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Nat.le_zero.1 hj, pow_zero, 𝒢.N_one]; linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : |(1 : ℝ) / N| ≤ 1 := by
      rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hN1 hN0.le
    have h2 : |(1 : ℝ) / N| = 1 / N := by rw [abs_div, abs_one, Nat.abs_cast]
    have hxN := hX _ h1
    have hyN := hY _ h1
    rw [h2] at hxN hyN
    have hm := 𝒢.mul_le (X (1 / N)) (Y (1 / N))
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    calc 𝒢.N (v N ^ j) ≤ j * 𝒢.N (v N) := 𝒢.N_pow_le _ _
      _ ≤ N * (L * (1 / N) + L * (1 / N)) := by
          have := 𝒢.nonneg (v N)
          gcongr
          simp only [hv]; linarith
      _ = 2 * L := by field_simp; ring
  obtain ⟨Z, hZlim, -⟩ := 𝒢.exists_ultralimit 𝒰 v (fun N => N) hM hδ hK hx
  have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t)) := by
    rintro t ⟨ht0, ht1⟩
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
    have htT : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    set K : ℝ := 4 * 𝒢.C * L ^ 2 * t ^ 2 with hK_def
    set p : ℕ → ℕ := fun N => ⌊t * N⌋₊ with hp_def
    have hpTop : Tendsto p (𝒰 : Filter ℕ) atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop ht0)
    have hp1 : ∀ᶠ N in (𝒰 : Filter ℕ), 1 ≤ p N := hpTop.eventually (eventually_ge_atTop 1)
    have hN1 : ∀ᶠ N in (𝒰 : Filter ℕ), 1 ≤ N := hM.eventually (eventually_ge_atTop 1)
    have hident : ∀ᶠ N in (𝒰 : Filter ℕ),
        v N ^ ⌊t * (N : ℝ)⌋ = trotterSeq X Y (p N) ((p N : ℝ) / N) := by
      filter_upwards [hp1] with N hN
      have hpN0 : ((p N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p N ≠ 0 by omega)
      rw [← Int.natCast_floor_eq_floor (by positivity), zpow_natCast, trotterSeq_def]
      simp only [hv]
      congr 3 <;> field_simp
    have h1 : Tendsto (fun N => trotterSeq X Y (p N) ((p N : ℝ) / N)) (𝒰 : Filter ℕ)
        (𝓝 (Z t)) := (hZlim t htI).congr' hident
    have h2 : Tendsto (fun N => 𝒢.d (trotterSeq X Y (p N) ((p N : ℝ) / N))
        (trotterSeq X Y (p N) t)) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hlim : Tendsto (fun N : ℕ => 6 * L / (N : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hM).const_div_atTop _
      refine squeeze_zero' (Eventually.of_forall fun N => 𝒢.d_nonneg _ _) ?_ hlim
      filter_upwards [hp1, hN1] with N hpN hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hfl := Nat.floor_le (by positivity : 0 ≤ t * N)
      have hfl' := Nat.lt_floor_add_one (t * N)
      have hpN' : ((p N : ℕ) : ℝ) ≤ t * N := hfl
      have hpN'' : t * N < (p N : ℝ) + 1 := hfl'
      have hp0 : (0 : ℝ) ≤ p N := Nat.cast_nonneg _
      have hu : |(p N : ℝ) / N| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one hN0]; nlinarith
      have hdiff : |(p N : ℝ) / N - t| ≤ 1 / N := by
        rw [abs_le]; constructor
        · rw [← sub_nonneg]
          have : (p N : ℝ) / N - t + 1 / N = ((p N : ℝ) + 1 - t * N) / N := by field_simp; ring
          rw [show (p N : ℝ) / N - t - -(1 / N) = (p N : ℝ) / N - t + 1 / N by ring, this]
          exact div_nonneg (by linarith) hN0.le
        · rw [← sub_nonneg]
          have : 1 / N - ((p N : ℝ) / N - t) = (1 + (t * N - p N)) / N := by field_simp; ring
          rw [this]; exact div_nonneg (by linarith) hN0.le
      have hdiff1 : |(p N : ℝ) / N - t| ≤ 1 :=
        hdiff.trans (div_le_one_of_le₀ (by exact_mod_cast hN) hN0.le)
      calc 𝒢.d (trotterSeq X Y (p N) ((p N : ℝ) / N)) (trotterSeq X Y (p N) t)
          ≤ 6 * L * |(p N : ℝ) / N - t| :=
            𝒢.d_trotterSeq_time_le hL hX hY hLT hpN hu htT hdiff1
        _ ≤ 6 * L * (1 / N) := by gcongr
        _ = 6 * L / N := by ring
    have h3 : Tendsto (fun N => trotterSeq X Y (p N) t) (𝒰 : Filter ℕ) (𝓝 (Z t)) :=
      𝒢.tendsto_of_tendsto_d h1 h2
    have hbound : ∀ n : ℕ, 1 ≤ n → 𝒢.d (trotterSeq X Y n t) (Z t) ≤ K / n := by
      intro n hn
      have hR : Tendsto (fun N => K / n + K / (p N : ℝ) + 𝒢.d (trotterSeq X Y (p N) t) (Z t))
          (𝒰 : Filter ℕ) (𝓝 (K / n + 0 + 𝒢.d (Z t) (Z t))) :=
        (tendsto_const_nhds.add ((tendsto_natCast_atTop_atTop.comp hpTop).const_div_atTop K)).add
          ((𝒢.continuous_d_left (Z t)).continuousAt.tendsto.comp h3)
      rw [𝒢.d_self, add_zero, add_zero] at hR
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hR ?_
      filter_upwards [hp1] with N hpN
      have hc := 𝒢.d_trotterSeq_le hL hX hY hLT htT hn hpN
      linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (p N) t) (Z t)]
    rw [𝒢.tendsto_nhds_iff]
    refine squeeze_zero' (Eventually.of_forall fun n => 𝒢.d_nonneg _ _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [𝒢.d_comm]; exact hbound n hn
  refine ⟨Z, fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos'
  ·
    obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
    have hu0 : 0 < u := by linarith
    have hlim := hpos u ⟨hu0, by linarith [ht.1]⟩
    have hXn : Tendsto (fun n : ℕ => X (u / n)) atTop (𝓝 1) := by
      have h0 := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat u)
      rw [OneParam.map_zero] at h0
      exact h0
    have hconj : Tendsto (fun n : ℕ => ((X (u / n))⁻¹ * trotterSeq X Y n u * X (u / n))⁻¹)
        atTop (𝓝 ((1⁻¹ * Z u * 1)⁻¹)) := ((hXn.inv.mul hlim).mul hXn).inv
    rw [inv_one, one_mul, mul_one, ← OneParam.map_neg] at hconj
    exact hconj.congr fun n => (trotterSeq_neg X Y n u).symm
  · simp
  · exact hpos t ⟨hpos', ht.2⟩
include 𝒢 in
theorem exists_isTrotterSum [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (X Y : OneParam G) : ∃ Z, IsTrotterSum X Y Z := by
  have hC := 𝒢.C_pos
  obtain ⟨T₁, hT₁, L₁, hL₁, h₁⟩ := 𝒢.oneParam_lipschitz X
  obtain ⟨T₂, hT₂, L₂, hL₂, h₂⟩ := 𝒢.oneParam_lipschitz Y
  obtain ⟨r₀, hr₀, hK⟩ := 𝒢.exists_isCompact_le
  set L := max L₁ L₂ with hL_def
  have hL0 : 0 ≤ L := le_max_of_le_left hL₁
  set ε : ℝ := min (16 * 𝒢.C ^ 2)⁻¹ (r₀ / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (half_pos hr₀)
  set c : ℝ := min (min T₁ T₂) (ε / (L + 1)) with hc_def
  have hc : 0 < c := lt_min (lt_min hT₁ hT₂) (by positivity)
  have hLc : L * c ≤ ε := by
    calc L * c ≤ L * (ε / (L + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hlip : ∀ Z : OneParam G, ∀ T' L', 0 < T' → c ≤ T' → L' ≤ L →
      (∀ s, |s| ≤ T' → 𝒢.N (Z s) ≤ L' * |s|) →
      ∀ s, |s| ≤ 1 → 𝒢.N (OneParam.rescale c Z s) ≤ (L * c) * |s| := by
    intro Z T' L' _ hcT hL' hZ s hs
    have hcs : |c * s| ≤ T' := by
      rw [abs_mul, abs_of_pos hc]
      calc c * |s| ≤ c * 1 := by gcongr
        _ ≤ T' := by linarith
    rw [OneParam.rescale_apply]
    refine (hZ _ hcs).trans ?_
    rw [abs_mul, abs_of_pos hc]
    have := abs_nonneg s
    calc L' * (c * |s|) ≤ L * (c * |s|) := by gcongr
      _ = L * c * |s| := by ring
  have hX' := hlip X T₁ L₁ hT₁ ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) h₁
  have hY' := hlip Y T₂ L₂ hT₂ ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _) h₂
  have h8 : 2 * (L * c) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    have : ε ≤ (16 * 𝒢.C ^ 2)⁻¹ := min_le_left _ _
    have e : 2 * (16 * 𝒢.C ^ 2)⁻¹ = (8 * 𝒢.C ^ 2)⁻¹ := by field_simp; norm_num
    linarith
  have hr : 2 * (L * c) ≤ r₀ := by
    have : ε ≤ r₀ / 2 := min_le_right _ _
    linarith
  obtain ⟨Z', hZ'⟩ := 𝒢.exists_trotter_of_small (mul_nonneg hL0 hc.le) hX' hY' h8
    (𝒢.isCompact_setOf_le_of_le hK hr)
  refine ⟨OneParam.rescale c⁻¹ Z', c, hc, fun t ht => ?_⟩
  have htI : c⁻¹ * t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le] at ht ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]; exact ht
  have := hZ' _ htI
  simp only [trotterSeq_rescale, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  simpa using this
theorem d_trotterSeq_add_le [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    𝒢.d (trotterSeq X Y n t) (OneParam.add X Y t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
  obtain ⟨T₀, hT₀, hW⟩ := isTrotterSum_add (𝒢.exists_isTrotterSum X Y)
  set W := OneParam.add X Y
  set K : ℝ := 4 * 𝒢.C * L ^ 2 * t ^ 2
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T₀)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT₀.le) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have htk : t / k ∈ Set.Icc (-T₀) T₀ := by
    rw [Set.mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT₀] at hk; linarith
  have hsub : Tendsto (fun n' : ℕ => trotterSeq X Y (k * n') t) atTop (𝓝 (W t)) := by
    have := (hW _ htk).pow k
    rw [← OneParam.map_natCast_mul, mul_div_cancel₀ _ hk0.ne'] at this
    simpa only [trotterSeq_mul] using this
  have hR : Tendsto (fun n' : ℕ => K / n + K / ((k * n' : ℕ) : ℝ) +
      𝒢.d (trotterSeq X Y (k * n') t) (W t)) atTop (𝓝 (K / n + 0 + 𝒢.d (W t) (W t))) := by
    refine (tendsto_const_nhds.add ?_).add
      ((𝒢.continuous_d_left (W t)).continuousAt.tendsto.comp hsub)
    exact (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' (by omega : 0 < k))).const_div_atTop K
  rw [𝒢.d_self, add_zero, add_zero] at hR
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hR ?_
  filter_upwards [eventually_ge_atTop 1] with n' hn'
  have hkn : 1 ≤ k * n' := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc := 𝒢.d_trotterSeq_le hL hX hY hLT ht hn hkn
  linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (k * n') t) (W t)]
theorem tendsto_trotter [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) :
    Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (OneParam.add X Y t)) := by
  rw [𝒢.tendsto_nhds_iff]
  refine squeeze_zero' (Eventually.of_forall fun n => 𝒢.d_nonneg _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (4 * 𝒢.C * L ^ 2 * t ^ 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [𝒢.d_comm]; exact 𝒢.d_trotterSeq_add_le hL hX hY hLT ht hn
theorem d_mul_add_le_sq [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) : 𝒢.d (X t * Y t) (OneParam.add X Y t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 := by
  have := 𝒢.d_trotterSeq_add_le hL hX hY hLT ht le_rfl
  simpa using this
theorem dist_mul_add_le [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    ∃ δ > 0, ∃ A, ∀ X Y : OneParam G,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 𝒢.N (X t) ≤ δ ∧ 𝒢.N (Y t) ≤ δ) →
      𝒢.d (X 1 * Y 1) (OneParam.add X Y 1) ≤ A * 𝒢.N (X 1) * 𝒢.N (Y 1) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  refine ⟨(16 * 𝒢.C ^ 3)⁻¹, by positivity, 2 * 𝒢.C ^ 3, fun X Y hXY => ?_⟩
  set δ : ℝ := (16 * 𝒢.C ^ 3)⁻¹ with hδ_def
  have hδ2 : δ ≤ (2 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  set L : ℝ := 2 * 𝒢.C * δ / 1 with hL_def
  have hLval : L = (8 * 𝒢.C ^ 2)⁻¹ := by rw [hL_def, hδ_def]; field_simp; ring
  have hL0 : 0 ≤ L := by rw [hLval]; positivity
  have hX := 𝒢.N_oneParam_le_of_le one_pos hδ2 fun t ht => (hXY t (abs_le.1 ht)).1
  have hY := 𝒢.N_oneParam_le_of_le one_pos hδ2 fun t ht => (hXY t (abs_le.1 ht)).2
  have hLT : L * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one, hLval]
  have hlim := 𝒢.tendsto_trotter hL0 hX hY hLT (t := 1) (by simp)
  have hR : Tendsto (fun n : ℕ => 𝒢.d (X 1 * Y 1) (trotterSeq X Y n 1)) atTop
      (𝓝 (𝒢.d (X 1 * Y 1) (OneParam.add X Y 1))) :=
    (𝒢.continuous_d_right _).continuousAt.tendsto.comp hlim
  refine le_of_tendsto hR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n : |(1 : ℝ) / n| ≤ 1 := by
    rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hn1 hn0.le
  have hsmall : ∀ Z : OneParam G, (∀ s, |s| ≤ 1 → 𝒢.N (Z s) ≤ L * |s|) →
      (n : ℝ) * 𝒢.N (Z (1 / n)) ≤ 𝒢.C⁻¹ := fun Z hZ => by
    have := hZ _ h1n
    rw [abs_div, abs_one, Nat.abs_cast] at this
    calc (n : ℝ) * 𝒢.N (Z (1 / n)) ≤ n * (L * (1 / n)) := by gcongr
      _ = L := by field_simp
      _ ≤ 𝒢.C⁻¹ := by rw [hLval]; exact 𝒢.inv8_le_inv
  have key := 𝒢.d_pow_mul_pow_le_pow (hsmall X hX) (hsmall Y hY)
  have e : ∀ Z : OneParam G, Z (1 / n) ^ n = Z 1 := fun Z => by
    rw [← OneParam.map_natCast_mul, mul_one_div_cancel hn0.ne']
  rw [e X, e Y] at key
  simpa [trotterSeq_def] using key
end GleasonNorm
def LieAlg (_𝒢 : GleasonNorm G) : Type _ := OneParam G
namespace LieAlg
variable {𝒢 : GleasonNorm G}
instance : FunLike (LieAlg 𝒢) ℝ G := inferInstanceAs (FunLike (OneParam G) ℝ G)
def ofOneParam (X : OneParam G) : LieAlg 𝒢 := X
def toOneParam (X : LieAlg 𝒢) : OneParam G := X
@[simp] theorem coe_toOneParam (X : LieAlg 𝒢) : ⇑(toOneParam X) = ⇑X := rfl
@[simp] theorem coe_ofOneParam (X : OneParam G) : ⇑(ofOneParam X : LieAlg 𝒢) = ⇑X := rfl
theorem ext {X Y : LieAlg 𝒢} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h
theorem map_add (X : LieAlg 𝒢) (s t : ℝ) : X (s + t) = X s * X t := OneParam.map_add X s t
@[simp] theorem map_zero (X : LieAlg 𝒢) : X 0 = 1 := OneParam.map_zero X
theorem continuous (X : LieAlg 𝒢) : Continuous X := OneParam.continuous X
instance : Zero (LieAlg 𝒢) := ⟨ofOneParam OneParam.one⟩
instance : Neg (LieAlg 𝒢) := ⟨fun X => ofOneParam (OneParam.rescale (-1) (toOneParam X))⟩
instance : SMul ℝ (LieAlg 𝒢) := ⟨fun c X => ofOneParam (OneParam.rescale c (toOneParam X))⟩
instance : Add (LieAlg 𝒢) :=
  ⟨fun X Y => ofOneParam (OneParam.add (toOneParam X) (toOneParam Y))⟩
@[simp] theorem zero_apply (t : ℝ) : (0 : LieAlg 𝒢) t = 1 := rfl
@[simp] theorem neg_apply (X : LieAlg 𝒢) (t : ℝ) : (-X) t = X (-t) := by
  change X (-1 * t) = X (-t); rw [neg_one_mul]
@[simp] theorem smul_apply (c : ℝ) (X : LieAlg 𝒢) (t : ℝ) : (c • X) t = X (c * t) := rfl
theorem add_def (X Y : LieAlg 𝒢) :
    X + Y = ofOneParam (OneParam.add (toOneParam X) (toOneParam Y)) := rfl
theorem add_apply (X Y : LieAlg 𝒢) (t : ℝ) :
    (X + Y) t = OneParam.add (toOneParam X) (toOneParam Y) t := rfl
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
theorem tendsto_apply_div_nhds_one (X : OneParam G) (t : ℝ) :
    Tendsto (fun n : ℕ => X (t / n)) atTop (𝓝 1) := by
  have h0 := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
  rw [OneParam.map_zero] at h0
  exact h0
theorem pow_apply_div (X : OneParam G) {n : ℕ} (hn : n ≠ 0) (t : ℝ) : X (t / n) ^ n = X t := by
  rw [← map_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
theorem isTrotterSum_of_eventually {X Y Z : OneParam G}
    (h : ∀ t, ∀ n : ℕ, n ≠ 0 → trotterSeq X Y n t = Z t) : IsTrotterSum X Y Z :=
  ⟨1, one_pos, fun t _ => tendsto_const_nhds.congr'
    ((eventually_ne_atTop 0).mono fun n hn => (h t n hn).symm)⟩
theorem isTrotterSum_one_left (X : OneParam G) : IsTrotterSum one X X :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, one_apply, one_mul, pow_apply_div X hn]
theorem isTrotterSum_one_right (X : OneParam G) : IsTrotterSum X one X :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, one_apply, mul_one, pow_apply_div X hn]
theorem isTrotterSum_neg_left (X : OneParam G) : IsTrotterSum (rescale (-1) X) X one :=
  isTrotterSum_of_eventually fun t n _ => by
    rw [trotterSeq_def, rescale_apply, neg_one_mul, OneParam.map_neg, inv_mul_cancel, one_pow,
      one_apply]
theorem isTrotterSum_rescale_add (X : OneParam G) (a b : ℝ) :
    IsTrotterSum (rescale a X) (rescale b X) (rescale (a + b) X) :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, rescale_apply, rescale_apply, ← OneParam.map_add, ← add_mul,
      rescale_apply, mul_div_assoc', pow_apply_div X hn]
theorem rescale_zero (X : OneParam G) : rescale 0 X = one := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp
theorem rescale_one (X : OneParam G) : rescale 1 X = X := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp
theorem rescale_rescale (a b : ℝ) (X : OneParam G) :
    rescale a (rescale b X) = rescale (b * a) X := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp [mul_assoc]
theorem trotterSeq_swap (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq Y X n t = (X (t / n))⁻¹ * trotterSeq X Y n t * X (t / n) := by
  rw [trotterSeq_def, trotterSeq_def]
  have h := conj_pow (a := (X (t / n))⁻¹) (b := X (t / n) * Y (t / n)) (i := n)
  rw [inv_inv] at h
  rw [← h]
  congr 1
  group
theorem IsTrotterSum.swap [IsTopologicalGroup G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) :
    IsTrotterSum Y X Z := by
  obtain ⟨T, hT, hZ⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have hX := X.tendsto_apply_div_nhds_one t
  have := ((hX.inv.mul (hZ t ht)).mul hX)
  rw [inv_one, one_mul, mul_one] at this
  exact this.congr fun n => (trotterSeq_swap X Y n t).symm
theorem trotterSeq_conj [ContinuousMul G] (g : G) (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq (conj g X) (conj g Y) n t = g * trotterSeq X Y n t * g⁻¹ := by
  rw [trotterSeq_def, trotterSeq_def, conj_apply, conj_apply, ← conj_pow]
  congr 1
  group
theorem IsTrotterSum.conj [IsTopologicalGroup G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z)
    (g : G) : IsTrotterSum (conj g X) (conj g Y) (conj g Z) := by
  obtain ⟨T, hT, hZ⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have := (tendsto_const_nhds (x := g)).mul (hZ t ht) |>.mul (tendsto_const_nhds (x := g⁻¹))
  exact this.congr fun n => (trotterSeq_conj g X Y n t).symm
variable [T2Space G]
theorem one_add (X : OneParam G) : add one X = X :=
  add_eq_of_isTrotterSum (isTrotterSum_one_left X)
theorem add_one (X : OneParam G) : add X one = X :=
  add_eq_of_isTrotterSum (isTrotterSum_one_right X)
theorem neg_add_cancel (X : OneParam G) : add (rescale (-1) X) X = one :=
  add_eq_of_isTrotterSum (isTrotterSum_neg_left X)
theorem rescale_add_rescale (X : OneParam G) (a b : ℝ) :
    add (rescale a X) (rescale b X) = rescale (a + b) X :=
  add_eq_of_isTrotterSum (isTrotterSum_rescale_add X a b)
theorem add_comm_of_exists [IsTopologicalGroup G] {X Y : OneParam G}
    (h : ∃ Z, IsTrotterSum X Y Z) : add Y X = add X Y :=
  add_eq_of_isTrotterSum (isTrotterSum_add h).swap
theorem rescale_add_of_exists {X Y : OneParam G} (h : ∃ Z, IsTrotterSum X Y Z) (c : ℝ) :
    add (rescale c X) (rescale c Y) = rescale c (add X Y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [rescale_zero, rescale_zero, rescale_zero, one_add]
  · exact add_eq_of_isTrotterSum ((isTrotterSum_add h).rescale hc)
theorem conj_add_of_exists [IsTopologicalGroup G] {X Y : OneParam G}
    (h : ∃ Z, IsTrotterSum X Y Z) (g : G) : add (conj g X) (conj g Y) = conj g (add X Y) :=
  add_eq_of_isTrotterSum ((isTrotterSum_add h).conj g)
end OneParam
namespace GleasonNorm
open OneParam
variable {𝒢 : GleasonNorm G}
def IsLip (𝒢 : GleasonNorm G) (X : OneParam G) (T L : ℝ) : Prop :=
  ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|
theorem IsLip.mono {X : OneParam G} {T L T' L' : ℝ} (h : 𝒢.IsLip X T L) (hT : T' ≤ T)
    (hL : L ≤ L') : 𝒢.IsLip X T' L' := fun s hs =>
  (h s (hs.trans hT)).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg s))
theorem exists_isLip_list (𝒢 : GleasonNorm G) (l : List (OneParam G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∃ L ≥ 0, L * T ≤ ε ∧ ∀ X ∈ l, 𝒢.IsLip X T L := by
  induction l with
  | nil => exact ⟨1, one_pos, 0, le_rfl, by simp [hε.le], by simp⟩
  | cons X l ih =>
    obtain ⟨T₁, hT₁, L₁, hL₁, h₁⟩ := 𝒢.oneParam_lipschitz X
    obtain ⟨T₂, hT₂, L₂, hL₂, -, h₂⟩ := ih
    set L := max L₁ L₂
    have hL : 0 ≤ L := le_max_of_le_left hL₁
    refine ⟨min (min T₁ T₂) (ε / (L + 1)), lt_min (lt_min hT₁ hT₂) (by positivity), L, hL, ?_, ?_⟩
    · calc L * min (min T₁ T₂) (ε / (L + 1)) ≤ L * (ε / (L + 1)) := by
            gcongr; exact min_le_right _ _
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    · intro Y hY
      rcases List.mem_cons.1 hY with rfl | hY
      · exact IsLip.mono h₁ ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)
      · exact (h₂ Y hY).mono ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _)
private theorem tendsto_zero_of_le_div {f : ℕ → ℝ} (K : ℝ) (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, 1 ≤ n → f n ≤ K / n) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall h0) ((eventually_ge_atTop 1).mono h)
    (tendsto_const_div_atTop_nhds_zero_nat K)
private theorem small_facts (𝒢 : GleasonNorm G) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (16 * 𝒢.C ^ 2)⁻¹) :
    x ≤ 𝒢.C⁻¹ ∧ 4 * 𝒢.C * x ^ 2 ≤ 𝒢.C⁻¹ ∧ 3 * x ≤ (4 * 𝒢.C ^ 2)⁻¹ ∧
      x ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hCx : 𝒢.C * x ≤ 1 / 16 := by
    have : 𝒢.C * x ≤ 𝒢.C * (16 * 𝒢.C ^ 2)⁻¹ := by gcongr
    have e : 𝒢.C * (16 * 𝒢.C ^ 2)⁻¹ = (16 * 𝒢.C)⁻¹ := by field_simp
    rw [e] at this
    exact this.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith))
  have h16 : (16 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have h1 : x ≤ 𝒢.C⁻¹ := hx.trans h16
  refine ⟨h1, ?_, ?_, hx.trans (inv_anti₀ (by positivity) (by nlinarith))⟩
  · calc 4 * 𝒢.C * x ^ 2 = 4 * (𝒢.C * x) * x := by ring
      _ ≤ 4 * (1 / 16) * x := by gcongr
      _ ≤ 𝒢.C⁻¹ := by linarith
  · have e : 3 * (16 * 𝒢.C ^ 2)⁻¹ = 3 / 4 * (4 * 𝒢.C ^ 2)⁻¹ := by field_simp; ring
    have : 0 ≤ (4 * 𝒢.C ^ 2)⁻¹ := by positivity
    linarith
theorem add_assoc' [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (𝒢 : GleasonNorm G)
    (X Y Z : OneParam G) : add (add X Y) Z = add X (add Y Z) := by
  have hC := 𝒢.C_pos
  set W := add X Y with hW_def
  set V := add Y Z with hV_def
  obtain ⟨T, hT, L, hL, hLT, hlip⟩ :=
    𝒢.exists_isLip_list [X, Y, Z, W, V] (ε := (16 * 𝒢.C ^ 2)⁻¹) (by positivity)
  have hX : 𝒢.IsLip X T L := hlip X (by simp)
  have hY : 𝒢.IsLip Y T L := hlip Y (by simp)
  have hZ : 𝒢.IsLip Z T L := hlip Z (by simp)
  have hW : 𝒢.IsLip W T L := hlip W (by simp)
  have hV : 𝒢.IsLip V T L := hlip V (by simp)
  obtain ⟨-, -, hL3, hL8⟩ := small_facts 𝒢 (mul_nonneg hL hT.le) hLT
  have key : ∀ t, |t| ≤ T → ∀ n : ℕ, 1 ≤ n →
      𝒢.d (trotterSeq W Z n t) ((X (t / n) * Y (t / n) * Z (t / n)) ^ n) ≤
        16 * 𝒢.C * L ^ 2 * t ^ 2 / n ∧
      𝒢.d (trotterSeq X V n t) ((X (t / n) * Y (t / n) * Z (t / n)) ^ n) ≤
        8 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
    intro t ht n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s := t / n with hs_def
    have hs_abs : |s| = |t| / n := by rw [hs_def, abs_div, Nat.abs_cast]
    have hsT : |s| ≤ T := by rw [hs_abs]; exact (div_le_self (abs_nonneg t) hn1).trans ht
    have hLs : L * |s| ≤ (16 * 𝒢.C ^ 2)⁻¹ := le_trans (by gcongr) hLT
    obtain ⟨hLsC, hLs2, -, -⟩ := small_facts 𝒢 (mul_nonneg hL (abs_nonneg s)) hLs
    have nX := hX s hsT
    have nY := hY s hsT
    have nZ := hZ s hsT
    have nW := hW s hsT
    have nV := hV s hsT
    have hnLs : (n : ℝ) * (L * |s|) = L * |t| := by rw [hs_abs]; field_simp
    have hLt : L * |t| ≤ L * T := by gcongr
    have hsq : 4 * 𝒢.C * L ^ 2 * s ^ 2 = 4 * 𝒢.C * (L * |s|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have p22W : 𝒢.d (X s * Y s) (W s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 :=
      𝒢.d_mul_add_le_sq hL hX hY hL8 hsT
    have p22V : 𝒢.d (Y s * Z s) (V s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 :=
      𝒢.d_mul_add_le_sq hL hY hZ hL8 hsT
    have hd1 : 𝒢.d (W s * Z s) (X s * Y s * Z s) ≤ 2 * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by
      have hWXY : 𝒢.d (W s) (X s * Y s) ≤ 𝒢.C⁻¹ := by
        rw [𝒢.d_comm]; exact p22W.trans (hsq ▸ hLs2)
      have h1 := 𝒢.d_mul_right_le hWXY (nZ.trans hLsC)
      have hCZ : 1 + 𝒢.C * 𝒢.N (Z s) ≤ 2 := by
        have : 𝒢.C * 𝒢.N (Z s) ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr; exact nZ.trans hLsC
        rw [mul_inv_cancel₀ hC.ne'] at this; linarith
      have h0 := 𝒢.d_nonneg (X s * Y s) (W s)
      calc 𝒢.d (W s * Z s) (X s * Y s * Z s)
          ≤ (1 + 𝒢.C * 𝒢.N (Z s)) * 𝒢.d (W s) (X s * Y s) := h1
        _ ≤ 2 * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by
            rw [𝒢.d_comm (W s)]; gcongr
    have hd2 : 𝒢.d (X s * V s) (X s * Y s * Z s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 := by
      rw [mul_assoc (X s), 𝒢.d_mul_left, 𝒢.d_comm]; exact p22V
    have hNb : (n : ℝ) * 𝒢.N (X s * Y s * Z s) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      have := 𝒢.mul_le (X s * Y s) (Z s)
      have := 𝒢.mul_le (X s) (Y s)
      calc (n : ℝ) * 𝒢.N (X s * Y s * Z s) ≤ n * (3 * (L * |s|)) := by gcongr; linarith
        _ = 3 * (L * |t|) := by rw [← hnLs]; ring
        _ ≤ 3 * (L * T) := by gcongr
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hL3
    have hNa : ∀ A : OneParam G, 𝒢.N (A s) ≤ L * |s| → ∀ B : OneParam G,
        𝒢.N (B s) ≤ L * |s| → (n : ℝ) * 𝒢.N (A s * B s) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      intro A hA B hB
      have := 𝒢.mul_le (A s) (B s)
      have h3 : 0 ≤ L * |t| := mul_nonneg hL (abs_nonneg t)
      calc (n : ℝ) * 𝒢.N (A s * B s) ≤ n * (2 * (L * |s|)) := by gcongr; linarith
        _ = 2 * (L * |t|) := by rw [← hnLs]; ring
        _ ≤ 3 * (L * T) := by linarith
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hL3
    have hp1 := 𝒢.d_pow_le_mul_d (hNa W nW Z nZ) hNb
    have hp2 := 𝒢.d_pow_le_mul_d (hNa X nX V nV) hNb
    have hs2 : (n : ℝ) * s ^ 2 = t ^ 2 / n := by rw [hs_def]; field_simp
    constructor
    · rw [trotterSeq_def]
      calc 𝒢.d ((W s * Z s) ^ n) ((X s * Y s * Z s) ^ n)
          ≤ 2 * n * 𝒢.d (W s * Z s) (X s * Y s * Z s) := hp1
        _ ≤ 2 * n * (2 * (4 * 𝒢.C * L ^ 2 * s ^ 2)) := by gcongr
        _ = 16 * 𝒢.C * L ^ 2 * (n * s ^ 2) := by ring
        _ = 16 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [hs2]; ring
    · rw [trotterSeq_def]
      calc 𝒢.d ((X s * V s) ^ n) ((X s * Y s * Z s) ^ n)
          ≤ 2 * n * 𝒢.d (X s * V s) (X s * Y s * Z s) := hp2
        _ ≤ 2 * n * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by gcongr
        _ = 8 * 𝒢.C * L ^ 2 * (n * s ^ 2) := by ring
        _ = 8 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [hs2]; ring
  obtain ⟨TS, hTS, hS⟩ := isTrotterSum_add (𝒢.exists_isTrotterSum W Z)
  symm
  refine add_eq_of_isTrotterSum ⟨min T TS, lt_min hT hTS, fun t ht => ?_⟩
  have htT : |t| ≤ T := abs_le.2 ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1,
    ht.2.trans (min_le_left _ _)⟩
  have htS : t ∈ Set.Icc (-TS) TS :=
    ⟨le_trans (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans (min_le_right _ _)⟩
  have h1 : Tendsto (fun n : ℕ => (X (t / n) * Y (t / n) * Z (t / n)) ^ n) atTop
      (𝓝 (add W Z t)) :=
    𝒢.tendsto_of_tendsto_d (hS t htS) (tendsto_zero_of_le_div _ (fun n => 𝒢.d_nonneg _ _)
      fun n hn => (key t htT n hn).1)
  exact 𝒢.tendsto_of_tendsto_d h1 (tendsto_zero_of_le_div _ (fun n => 𝒢.d_nonneg _ _)
    fun n hn => by rw [𝒢.d_comm]; exact (key t htT n hn).2)
end GleasonNorm
namespace LieAlg
open OneParam
section Basic
variable {𝒢 : GleasonNorm G}
@[simp] theorem map_neg (X : LieAlg 𝒢) (t : ℝ) : X (-t) = (X t)⁻¹ := OneParam.map_neg X t
theorem map_sub (X : LieAlg 𝒢) (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := OneParam.map_sub X s t
theorem map_natCast_mul (X : LieAlg 𝒢) (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n :=
  OneParam.map_natCast_mul X n t
theorem map_intCast_mul (X : LieAlg 𝒢) (n : ℤ) (t : ℝ) : X (n * t) = X t ^ n :=
  OneParam.map_intCast_mul X n t
theorem commute (X : LieAlg 𝒢) (s t : ℝ) : Commute (X s) (X t) := OneParam.commute X s t
@[simp] theorem toOneParam_apply (X : LieAlg 𝒢) (t : ℝ) : toOneParam X t = X t := rfl
end Basic
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {𝒢 : GleasonNorm G}
theorem isTrotterSum_add (X Y : LieAlg 𝒢) :
    IsTrotterSum (toOneParam X) (toOneParam Y) (toOneParam (X + Y)) :=
  OneParam.isTrotterSum_add (𝒢.exists_isTrotterSum _ _)
instance : AddCommGroup (LieAlg 𝒢) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc X Y Z := 𝒢.add_assoc' (toOneParam X) (toOneParam Y) (toOneParam Z)
  zero_add X := OneParam.one_add (toOneParam X)
  add_zero X := OneParam.add_one (toOneParam X)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := OneParam.neg_add_cancel (toOneParam X)
  add_comm X Y := OneParam.add_comm_of_exists (𝒢.exists_isTrotterSum (toOneParam Y) (toOneParam X))
instance : Module ℝ (LieAlg 𝒢) where
  smul := (· • ·)
  one_smul X := LieAlg.ext fun t => by simp
  mul_smul a b X := LieAlg.ext fun t => by simp only [smul_apply]; ring_nf
  smul_zero c := LieAlg.ext fun t => by simp
  smul_add c X Y :=
    (OneParam.rescale_add_of_exists (𝒢.exists_isTrotterSum (toOneParam X) (toOneParam Y)) c).symm
  add_smul a b X := (OneParam.rescale_add_rescale (toOneParam X) a b).symm
  zero_smul X := LieAlg.ext fun t => by simp
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem natCast_smul_apply (n : ℕ) (X : LieAlg 𝒢) (t : ℝ) : ((n : ℝ) • X) t = X t ^ n := by
  rw [smul_apply]; exact OneParam.map_natCast_mul (toOneParam X) n t
def conj (g : G) : LieAlg 𝒢 →ₗ[ℝ] LieAlg 𝒢 where
  toFun X := ofOneParam (OneParam.conj g (toOneParam X))
  map_add' X Y :=
    (OneParam.conj_add_of_exists (𝒢.exists_isTrotterSum (toOneParam X) (toOneParam Y)) g).symm
  map_smul' _ _ := LieAlg.ext fun _ => rfl
@[simp] theorem conj_apply (g : G) (X : LieAlg 𝒢) (t : ℝ) : conj g X t = g * X t * g⁻¹ := rfl
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace WeakGleasonNorm
variable (𝒩 : WeakGleasonNorm G)
theorem N_le_of_isLip {X : OneParam G} {T L : ℝ} (hT : 0 < T)
    (hX : ∀ s, |s| ≤ T → 𝒩.N (X s) ≤ L * |s|) (t : ℝ) : 𝒩.N (X t) ≤ L * |t| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT.le) hk
  have hs : |t / k| ≤ T := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT] at hk; linarith
  have e : X t = X (t / k) ^ k := by rw [← OneParam.map_natCast_mul, mul_div_cancel₀ _ hk0.ne']
  rw [e]
  calc 𝒩.N (X (t / k) ^ k) ≤ k * 𝒩.N (X (t / k)) := 𝒩.N_pow_le _ _
    _ ≤ k * (L * |t / k|) := by gcongr; exact hX _ hs
    _ = L * |t| := by rw [abs_div, Nat.abs_cast]; field_simp
theorem exists_N_le_mul_abs (X : OneParam G) : ∃ L ≥ 0, ∀ t, 𝒩.N (X t) ≤ L * |t| := by
  obtain ⟨T, hT, L, hL, h⟩ := 𝒩.oneParam_lipschitz X
  exact ⟨L, hL, 𝒩.N_le_of_isLip hT h⟩
def oneParamNorm (X : OneParam G) : ℝ := ⨆ t : Set.Ioi (0 : ℝ), 𝒩.N (X t) / t
instance : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
theorem bddAbove_oneParamNorm (X : OneParam G) :
    BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) => 𝒩.N (X t) / t) := by
  obtain ⟨L, -, h⟩ := 𝒩.exists_N_le_mul_abs X
  refine ⟨L, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have h1 := h t
  have ht' : (0 : ℝ) < t := ht
  rw [abs_of_pos ht'] at h1
  show 𝒩.N (X t) / t ≤ L
  rwa [div_le_iff₀ ht']
theorem N_le_oneParamNorm_mul (X : OneParam G) (t : ℝ) :
    𝒩.N (X t) ≤ 𝒩.oneParamNorm X * |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h' : (0 : ℝ) < -t := neg_pos.2 h
    have := le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨-t, h'⟩
    simp only at this
    rw [div_le_iff₀ h', OneParam.map_neg, 𝒩.N_inv] at this
    rwa [abs_of_neg h]
  · simp
  · have := le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨t, h⟩
    simp only at this
    rw [div_le_iff₀ h] at this
    rwa [abs_of_pos h]
theorem oneParamNorm_le {X : OneParam G} {L : ℝ} (h : ∀ t, 0 < t → 𝒩.N (X t) ≤ L * t) :
    𝒩.oneParamNorm X ≤ L :=
  ciSup_le fun ⟨t, ht⟩ => by
    have ht' : (0 : ℝ) < t := ht
    show 𝒩.N (X t) / t ≤ L
    rw [div_le_iff₀ ht']; exact h t ht'
theorem oneParamNorm_nonneg (X : OneParam G) : 0 ≤ 𝒩.oneParamNorm X :=
  le_trans (by simpa using 𝒩.nonneg (X 1))
    (le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨1, Set.mem_Ioi.2 one_pos⟩)
end WeakGleasonNorm
namespace LieAlg
open OneParam
variable {𝒢 : GleasonNorm G}
instance : Norm (LieAlg 𝒢) := ⟨fun X => 𝒢.oneParamNorm (toOneParam X)⟩
theorem norm_def (X : LieAlg 𝒢) : ‖X‖ = 𝒢.oneParamNorm (toOneParam X) := rfl
theorem N_apply_le (X : LieAlg 𝒢) (t : ℝ) : 𝒢.N (X t) ≤ ‖X‖ * |t| :=
  𝒢.N_le_oneParamNorm_mul (toOneParam X) t
theorem norm_le_of_forall {X : LieAlg 𝒢} {L : ℝ} (h : ∀ t, 0 < t → 𝒢.N (X t) ≤ L * t) :
    ‖X‖ ≤ L :=
  𝒢.oneParamNorm_le h
theorem norm_le_of_forall_abs {X : LieAlg 𝒢} {L : ℝ} (h : ∀ t, 𝒢.N (X t) ≤ L * |t|) : ‖X‖ ≤ L :=
  norm_le_of_forall fun t ht => by simpa [abs_of_pos ht] using h t
theorem norm_nonneg' (X : LieAlg 𝒢) : 0 ≤ ‖X‖ := 𝒢.oneParamNorm_nonneg (toOneParam X)
theorem norm_zero' : ‖(0 : LieAlg 𝒢)‖ = 0 :=
  le_antisymm (norm_le_of_forall fun t _ => by simp) (norm_nonneg' _)
theorem norm_smul_le' (c : ℝ) (X : LieAlg 𝒢) : ‖c • X‖ ≤ |c| * ‖X‖ :=
  norm_le_of_forall fun t ht => by
    rw [smul_apply]
    refine (N_apply_le X (c * t)).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos ht]; ring
theorem norm_smul' (c : ℝ) (X : LieAlg 𝒢) : ‖c • X‖ = |c| * ‖X‖ := by
  refine le_antisymm (norm_smul_le' c X) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [norm_nonneg']
  have e : c⁻¹ • c • X = X := LieAlg.ext fun t => by
    rw [smul_apply, smul_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have h := norm_smul_le' c⁻¹ (c • X)
  rw [e, abs_inv] at h
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [inv_mul_eq_div, le_div_iff₀ hc'] at h
  linarith
theorem eq_zero_of_norm_eq_zero {X : LieAlg 𝒢} (h : ‖X‖ = 0) : X = 0 :=
  LieAlg.ext fun t => by
    have := N_apply_le X t
    rw [h, zero_mul] at this
    rw [zero_apply]
    exact 𝒢.eq_one _ (le_antisymm this (𝒢.nonneg _))
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
theorem N_add_apply_le (X Y : LieAlg 𝒢) (t : ℝ) : 𝒢.N ((X + Y) t) ≤ (‖X‖ + ‖Y‖) * |t| := by
  obtain ⟨T, hT, hS⟩ := isTrotterSum_add X Y
  refine 𝒢.N_le_of_isLip hT (fun s hs => ?_) t
  have hlim := hS s (abs_le.1 hs)
  refine le_of_tendsto ((𝒢.continuous.tendsto _).comp hlim) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  show 𝒢.N (trotterSeq (toOneParam X) (toOneParam Y) n s) ≤ (‖X‖ + ‖Y‖) * |s|
  rw [trotterSeq_def]
  have h1 := 𝒢.N_pow_le (X (s / n) * Y (s / n)) n
  have h2 := 𝒢.mul_le (X (s / n)) (Y (s / n))
  have h3 := N_apply_le X (s / n)
  have h4 := N_apply_le Y (s / n)
  rw [abs_div, Nat.abs_cast] at h3 h4
  calc 𝒢.N ((X (s / n) * Y (s / n)) ^ n) ≤ n * (‖X‖ * (|s| / n) + ‖Y‖ * (|s| / n)) := by
        refine h1.trans ?_; gcongr; linarith
    _ = (‖X‖ + ‖Y‖) * |s| := by field_simp
theorem norm_add_le' (X Y : LieAlg 𝒢) : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ :=
  norm_le_of_forall_abs (N_add_apply_le X Y)
theorem normedSpaceCore : NormedSpace.Core ℝ (LieAlg 𝒢) where
  norm_nonneg := norm_nonneg'
  norm_smul c X := by rw [norm_smul', Real.norm_eq_abs]
  norm_triangle := norm_add_le'
  norm_eq_zero_iff X := ⟨eq_zero_of_norm_eq_zero, fun h => h ▸ norm_zero'⟩
instance : NormedAddCommGroup (LieAlg 𝒢) := NormedAddCommGroup.ofCore normedSpaceCore
instance : NormedSpace ℝ (LieAlg 𝒢) := NormedSpace.ofCore normedSpaceCore
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
@[simp] theorem norm_neg_apply_le (X : LieAlg 𝒢) (t : ℝ) : 𝒢.N ((-X) t) ≤ ‖X‖ * |t| := by
  rw [neg_apply, map_neg, 𝒢.N_inv]; exact N_apply_le X t
theorem norm_sub_le_d {X Y : LieAlg 𝒢} (hX : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hY : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹) : ‖X - Y‖ ≤ 4 * 𝒢.C * 𝒢.d (X 1) (Y 1) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set r₀ : ℝ := (8 * 𝒢.C ^ 2)⁻¹ with hr₀_def
  set D := 𝒢.d (X 1) (Y 1) with hD_def
  have hD : 0 ≤ D := 𝒢.d_nonneg _ _
  have hr0 : 0 ≤ r₀ := by positivity
  have hr4 : r₀ ≤ (4 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hrC : 2 * r₀ ≤ 𝒢.C⁻¹ := by
    have e : 2 * r₀ = (4 * 𝒢.C ^ 2)⁻¹ := by rw [hr₀_def]; field_simp; norm_num
    rw [e]; exact inv_anti₀ hC (by nlinarith)
  have lipX : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam X s) ≤ r₀ * |s| := fun s _ =>
    (N_apply_le X s).trans (by gcongr)
  have lipY' : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam (-Y) s) ≤ r₀ * |s| := fun s _ =>
    (norm_neg_apply_le Y s).trans (by gcongr)
  have hr8 : r₀ * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one]
  have step : ∀ m : ℕ, 1 ≤ m → 𝒢.N ((X - Y) (1 / m)) ≤ 4 * 𝒢.C * D / m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1m : |(1 : ℝ) / m| ≤ 1 := by
      rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hm1 hm0.le
    have hlim := 𝒢.tendsto_trotter hr0 lipX lipY' hr8 h1m
    have e : OneParam.add (toOneParam X) (toOneParam (-Y)) (1 / m) = (X - Y) (1 / m) := by
      rw [sub_eq_add_neg]; rfl
    rw [e] at hlim
    refine le_of_tendsto ((𝒢.continuous.tendsto _).comp hlim) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmn0 : (0 : ℝ) < m * n := by positivity
    have hs : (1 : ℝ) / m / n = 1 / (m * n) := by rw [div_div]
    set g := X (1 / (m * n)) with hg_def
    set h := Y (1 / (m * n)) with hh_def
    have eg : toOneParam X ((1 : ℝ) / m / n) = g := by rw [hs]; rfl
    have eh : toOneParam (-Y) ((1 : ℝ) / m / n) = h⁻¹ := by
      show (-Y) _ = _; rw [neg_apply, map_neg, hs]
    show 𝒢.N (trotterSeq (toOneParam X) (toOneParam (-Y)) n (1 / m)) ≤ 4 * 𝒢.C * D / m
    rw [trotterSeq_def, eg, eh]
    have habs : |(1 : ℝ) / (m * n)| = 1 / (m * n) := abs_of_pos (by positivity)
    have hNg : 𝒢.N g ≤ r₀ * (1 / (m * n)) := by
      have := N_apply_le X (1 / (m * n)); rw [habs] at this; exact this.trans (by gcongr)
    have hNh : 𝒢.N h ≤ r₀ * (1 / (m * n)) := by
      have := N_apply_le Y (1 / (m * n)); rw [habs] at this; exact this.trans (by gcongr)
    have hsmall : r₀ * (1 / (m * n)) ≤ r₀ := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [mul_one_div]; exact div_le_self hr0 (one_le_mul_of_one_le_of_one_le hm1 hn1)
    have hconj : 𝒢.N (g * h⁻¹) ≤ 2 * 𝒢.d g h := by
      have e1 : g * h⁻¹ = h * (h⁻¹ * g) * h⁻¹ := by group
      have hNhC : 𝒢.N h ≤ 𝒢.C⁻¹ := by linarith
      have hdhg : 𝒢.N (h⁻¹ * g) ≤ 𝒢.C⁻¹ := by
        have := 𝒢.mul_le h⁻¹ g; rw [𝒢.N_inv] at this; linarith
      have := 𝒢.N_conj_le hdhg hNhC
      rw [← e1] at this
      have hCh : 1 + 𝒢.C * 𝒢.N h ≤ 2 := by
        have : 𝒢.C * 𝒢.N h ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
        rw [mul_inv_cancel₀ hC.ne'] at this; linarith
      have hdd : 𝒢.N (h⁻¹ * g) = 𝒢.d g h := by rw [𝒢.d_comm]; rfl
      calc 𝒢.N (g * h⁻¹) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N (h⁻¹ * g) := this
        _ ≤ 2 * 𝒢.N (h⁻¹ * g) := by gcongr; exact 𝒢.nonneg _
        _ = 2 * 𝒢.d g h := by rw [hdd]
    have hgmn : ((m * n : ℕ) : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      push_cast
      calc (m : ℝ) * n * 𝒢.N g ≤ m * n * (r₀ * (1 / (m * n))) := by gcongr
        _ = r₀ := by field_simp
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have hhmn : ((m * n : ℕ) : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      push_cast
      calc (m : ℝ) * n * 𝒢.N h ≤ m * n * (r₀ * (1 / (m * n))) := by gcongr
        _ = r₀ := by field_simp
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have h16 := 𝒢.mul_d_le_d_pow hgmn hhmn
    have egp : g ^ (m * n) = X 1 := by
      rw [hg_def, ← map_natCast_mul]; congr 1; push_cast; field_simp
    have ehp : h ^ (m * n) = Y 1 := by
      rw [hh_def, ← map_natCast_mul]; congr 1; push_cast; field_simp
    rw [egp, ehp] at h16
    push_cast at h16
    have hdgh : 𝒢.d g h ≤ 2 * 𝒢.C * D / (m * n) := by rw [le_div_iff₀ hmn0]; linarith
    calc 𝒢.N ((g * h⁻¹) ^ n) ≤ n * 𝒢.N (g * h⁻¹) := 𝒢.N_pow_le _ _
      _ ≤ n * (2 * (2 * 𝒢.C * D / (m * n))) := by gcongr; linarith
      _ = 4 * 𝒢.C * D / m := by field_simp; ring
  have hall : ∀ t, 0 < t → 𝒢.N ((X - Y) t) ≤ 4 * 𝒢.C * D * t := by
    intro t ht
    have hq : Tendsto (fun m : ℕ => (⌊t * m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
    have hcont : Tendsto (fun m : ℕ => 𝒢.N ((X - Y) ((⌊t * m⌋₊ : ℝ) / m))) atTop
        (𝓝 (𝒢.N ((X - Y) t))) :=
      (𝒢.continuous.tendsto _).comp (((X - Y).continuous.tendsto t).comp hq)
    refine le_of_tendsto_of_tendsto hcont (hq.const_mul (4 * 𝒢.C * D)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : (X - Y) ((⌊t * m⌋₊ : ℝ) / m) = (X - Y) (1 / m) ^ ⌊t * m⌋₊ := by
      rw [← map_natCast_mul]; congr 1; ring
    rw [e]
    calc 𝒢.N ((X - Y) (1 / m) ^ ⌊t * m⌋₊) ≤ ⌊t * m⌋₊ * 𝒢.N ((X - Y) (1 / m)) := 𝒢.N_pow_le _ _
      _ ≤ ⌊t * m⌋₊ * (4 * 𝒢.C * D / m) := by gcongr; exact step m hm
      _ = 4 * 𝒢.C * D * ((⌊t * m⌋₊ : ℝ) / m) := by ring
  exact norm_le_of_forall fun t ht => by
    have := hall t ht; linarith
theorem d_le_norm_sub {X Y : LieAlg 𝒢} (hX : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hY : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹) : 𝒢.d (X 1) (Y 1) ≤ 2 * ‖X - Y‖ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set r₀ : ℝ := (8 * 𝒢.C ^ 2)⁻¹ with hr₀_def
  have hr0 : 0 ≤ r₀ := by positivity
  have hr4 : r₀ ≤ (4 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have lipX' : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam (-X) s) ≤ r₀ * |s| := fun s _ =>
    (norm_neg_apply_le X s).trans (by gcongr)
  have lipY : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam Y s) ≤ r₀ * |s| := fun s _ =>
    (N_apply_le Y s).trans (by gcongr)
  have hr8 : r₀ * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      𝒢.d (X 1) (Y 1) ≤ 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s : ℝ := 1 / n with hs_def
    have hs_abs : |s| = 1 / n := abs_of_pos (by positivity)
    have hs1 : |s| ≤ 1 := by rw [hs_abs]; exact div_le_one_of_le₀ hn1 hn0.le
    have e1 : ∀ Z : LieAlg 𝒢, Z s ^ n = Z 1 := fun Z => by
      rw [← map_natCast_mul, hs_def, mul_one_div_cancel hn0.ne']
    have hsmall : ∀ Z : LieAlg 𝒢, ‖Z‖ ≤ r₀ → (n : ℝ) * 𝒢.N (Z s) ≤ (4 * 𝒢.C ^ 2)⁻¹ :=
      fun Z hZ => by
        have := N_apply_le Z s
        rw [hs_abs] at this
        calc (n : ℝ) * 𝒢.N (Z s) ≤ n * (r₀ * (1 / n)) := by gcongr; exact this.trans (by gcongr)
          _ = r₀ := by field_simp
          _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have hb := 𝒢.d_pow_le_mul_d (hsmall X hX) (hsmall Y hY)
    rw [e1, e1] at hb
    have p22 := 𝒢.d_mul_add_le_sq hr0 lipX' lipY hr8 hs1
    have e2 : OneParam.add (toOneParam (-X)) (toOneParam Y) s = (-X + Y) s := rfl
    rw [e2] at p22
    have e3 : 𝒢.d (X s) (Y s) = 𝒢.N ((-X) s * Y s) := by
      rw [WeakGleasonNorm.d_def, neg_apply, map_neg]
    have hnorm : ‖-X + Y‖ = ‖X - Y‖ := by rw [neg_add_eq_sub, norm_sub_rev]
    have hN := N_apply_le (-X + Y) s
    rw [hnorm, hs_abs] at hN
    have htri := 𝒢.d_triangle 1 ((-X + Y) s) ((-X) s * Y s)
    rw [𝒢.d_one_left, 𝒢.d_one_left, 𝒢.d_comm] at htri
    have hds : 𝒢.d (X s) (Y s) ≤ ‖X - Y‖ * (1 / n) + 4 * 𝒢.C * r₀ ^ 2 * s ^ 2 := by
      show 𝒢.d (toOneParam X s) (toOneParam Y s) ≤ _
      rw [show toOneParam X s = X s from rfl, show toOneParam Y s = Y s from rfl, e3]
      have : 𝒢.d (toOneParam (-X) s * toOneParam Y s) ((-X + Y) s) ≤ 4 * 𝒢.C * r₀ ^ 2 * s ^ 2 :=
        p22
      change 𝒢.d ((-X) s * Y s) ((-X + Y) s) ≤ _ at this
      linarith
    calc 𝒢.d (X 1) (Y 1) ≤ 2 * n * 𝒢.d (X s) (Y s) := hb
      _ ≤ 2 * n * (‖X - Y‖ * (1 / n) + 4 * 𝒢.C * r₀ ^ 2 * s ^ 2) := by gcongr
      _ = 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n := by rw [hs_def]; field_simp; ring
  have hR : Tendsto (fun n : ℕ => 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n) atTop
      (𝓝 (2 * ‖X - Y‖ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hR
  exact ge_of_tendsto hR ((eventually_ge_atTop 1).mono hbound)
theorem isCompact_closedBall_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒢.N g ≤ r}) : IsCompact (Metric.closedBall (0 : LieAlg 𝒢) r) := by
  classical
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro 𝒰 hball
  set F : LieAlg 𝒢 → OneParam G := fun i => if ‖i‖ ≤ r then toOneParam i else OneParam.one
    with hF_def
  have hF : ∀ i t, |t| ≤ 1 → 𝒢.N (F i t) ≤ r * |t| := by
    intro i t _
    by_cases hi : ‖i‖ ≤ r
    · simp only [hF_def, hi, ↓reduceIte]
      exact (N_apply_le i t).trans (by gcongr)
    · simp only [hF_def, hi, ↓reduceIte, OneParam.one_apply, 𝒢.N_one]
      exact mul_nonneg hr0 (abs_nonneg t)
  have hK' : IsCompact {g | 𝒢.N g ≤ r * 1} := by simpa using hK
  obtain ⟨Y, hYlim, hYb⟩ := 𝒢.exists_ultralimit_oneParam 𝒰 F one_pos hK' hF
  set φ : LieAlg 𝒢 := ofOneParam Y with hφ_def
  have hφ : ‖φ‖ ≤ r := norm_le_of_forall_abs fun t =>
    𝒢.N_le_of_isLip one_pos (fun s hs => hYb s (abs_le.1 hs)) t
  refine ⟨φ, mem_closedBall_zero_iff.2 hφ, ?_⟩
  have hd : Tendsto (fun i => 𝒢.d (F i 1) (Y 1)) (𝒰 : Filter (LieAlg 𝒢)) (𝓝 0) := by
    have h := (𝒢.continuous_d_left (Y 1)).continuousAt.tendsto.comp
      (hYlim 1 ⟨by norm_num, le_rfl⟩)
    rw [𝒢.d_self] at h
    exact h
  have hnorm : Tendsto (fun i => ‖i - φ‖) (𝒰 : Filter (LieAlg 𝒢)) (𝓝 0) := by
    have hd' := hd.const_mul (4 * 𝒢.C)
    rw [mul_zero] at hd'
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hd'
    filter_upwards [hball] with i hi
    have hi' : ‖i‖ ≤ r := mem_closedBall_zero_iff.1 hi
    have hFi : F i = toOneParam i := by simp only [hF_def, hi', ↓reduceIte]
    rw [hFi]
    exact norm_sub_le_d (hi'.trans hr) (hφ.trans hr)
  exact Filter.tendsto_id'.1 (tendsto_iff_norm_sub_tendsto_zero.2 hnorm)
theorem exists_isCompact_closedBall :
    ∃ r > 0, IsCompact (Metric.closedBall (0 : LieAlg 𝒢) r) := by
  obtain ⟨r₀, hr₀, hK⟩ := 𝒢.exists_isCompact_le
  have hC := 𝒢.C_pos
  set r := min r₀ (8 * 𝒢.C ^ 2)⁻¹
  exact ⟨r, lt_min hr₀ (by positivity), isCompact_closedBall_of_le
    (le_min hr₀.le (by positivity)) (min_le_right _ _)
    (𝒢.isCompact_setOf_le_of_le hK (min_le_left _ _))⟩
instance : FiniteDimensional ℝ (LieAlg 𝒢) := by
  obtain ⟨r, hr, h⟩ := exists_isCompact_closedBall (𝒢 := 𝒢)
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ hr h
theorem continuousAt_exp_of_norm_lt {X₀ : LieAlg 𝒢} (h : ‖X₀‖ < (8 * 𝒢.C ^ 2)⁻¹) :
    ContinuousAt (fun X : LieAlg 𝒢 => X 1) X₀ := by
  rw [ContinuousAt, 𝒢.tendsto_nhds_iff]
  have hball : ∀ᶠ X in 𝓝 X₀, ‖X‖ < (8 * 𝒢.C ^ 2)⁻¹ :=
    (continuous_norm.tendsto X₀).eventually (gt_mem_nhds h)
  have hlim : Tendsto (fun X : LieAlg 𝒢 => 2 * ‖X₀ - X‖) (𝓝 X₀) (𝓝 0) := by
    have h2 : Continuous fun X : LieAlg 𝒢 => ‖X₀ - X‖ := (continuous_const.sub continuous_id).norm
    have := (h2.tendsto X₀).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun X => 𝒢.d_nonneg _ _) ?_ hlim
  filter_upwards [hball] with X hX
  exact d_le_norm_sub h.le hX.le
theorem continuous_exp : Continuous fun X : LieAlg 𝒢 => X 1 := by
  have hC := 𝒢.C_pos
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (‖X₀‖ / (8 * 𝒢.C ^ 2)⁻¹)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by positivity)) hk
  have e : (fun X : LieAlg 𝒢 => X 1) = fun X => ((k : ℝ)⁻¹ • X) 1 ^ k := funext fun X => by
    rw [smul_apply, mul_one, ← map_natCast_mul, mul_inv_cancel₀ hk0.ne']
  rw [e]
  have h1 : ‖(k : ℝ)⁻¹ • X₀‖ < (8 * 𝒢.C ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_lt_iff₀ hk0]
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  exact ((continuousAt_exp_of_norm_lt h1).comp (continuous_const_smul _).continuousAt).pow k
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace LieAlg
open OneParam
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {𝒢 : GleasonNorm G}
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem N_apply_one_le (X : LieAlg 𝒢) : 𝒢.N (X 1) ≤ ‖X‖ := by
  simpa using N_apply_le X 1
private theorem image_closedBall_mem_nhds_aux {r : ℝ} (hr : 0 < r)
    (hr₀ : r ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 r ∈ 𝓝 (1 : G) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set e : LieAlg 𝒢 → G := fun X => X 1 with he_def
  set K := Metric.closedBall (0 : LieAlg 𝒢) r with hK_def
  have he0 : e 0 = 1 := rfl
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ g : G, 𝒢.N g < 1 / ((n : ℝ) + 1) ∧ g ∉ e '' K := by
    intro n
    by_contra h
    push Not at h
    exact hnot (Filter.mem_of_superset (𝒢.setOf_lt_mem_nhds (by positivity)) fun g hg => h g hg)
  choose g hgN hgK using hseq
  have hKc : IsCompact K := isCompact_closedBall 0 r
  have hmin : ∀ n, ∃ ψ ∈ K, IsMinOn (fun X => 𝒢.d (g n) (e X)) K ψ := fun n =>
    hKc.exists_isMinOn ⟨0, Metric.mem_closedBall_self hr.le⟩
      ((𝒢.continuous_d_right _).comp continuous_exp).continuousOn
  choose ψ hψK hψmin using hmin
  set h : ℕ → G := fun n => e (ψ n) with hh_def
  set k : ℕ → G := fun n => (h n)⁻¹ * g n with hk_def
  have hgk : ∀ n, g n = h n * k n := fun n => by simp [hk_def]
  have hkd : ∀ n, 𝒢.N (k n) = 𝒢.d (g n) (h n) := fun n => by
    rw [𝒢.d_comm]; rfl
  have hkg : ∀ n, 𝒢.N (k n) ≤ 𝒢.N (g n) := fun n => by
    rw [hkd]
    have := (isMinOn_iff.1 (hψmin n)) 0 (Metric.mem_closedBall_self hr.le)
    simpa [he0] using this
  have hkpos : ∀ n, 0 < 𝒢.N (k n) := fun n => by
    refine 𝒢.N_pos fun h1 => hgK n ⟨ψ n, hψK n, ?_⟩
    have : g n = h n := by rw [hgk n, h1, mul_one]
    exact this.symm
  have hhg : ∀ n, 𝒢.N (h n) ≤ 2 * 𝒢.N (g n) := fun n => by
    have := 𝒢.d_triangle 1 (g n) (h n)
    rw [𝒢.d_one_left, 𝒢.d_one_left, ← hkd] at this
    linarith [hkg n]
  have hψh : ∀ n, ‖ψ n‖ ≤ 4 * 𝒢.C * 𝒢.N (h n) := fun n => by
    have hψr : ‖ψ n‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 (hψK n)).trans hr₀
    have := norm_sub_le_d hψr (by rw [norm_zero']; positivity)
    rwa [sub_zero, zero_apply, 𝒢.d_one_right] at this
  have hg0 : Tendsto (fun n => 𝒢.N (g n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => 𝒢.nonneg _) (fun n => (hgN n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hk0 : Tendsto (fun n => 𝒢.N (k n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => 𝒢.nonneg _) hkg hg0
  have hh0 : Tendsto (fun n => 𝒢.N (h n)) atTop (𝓝 0) := by
    have := hg0.const_mul 2; rw [mul_zero] at this
    exact squeeze_zero (fun n => 𝒢.nonneg _) hhg this
  have hψ0 : Tendsto (fun n => ‖ψ n‖) atTop (𝓝 0) := by
    have := hh0.const_mul (4 * 𝒢.C); rw [mul_zero] at this
    exact squeeze_zero (fun n => norm_nonneg _) hψh this
  obtain ⟨rK, hrK, hKK⟩ := 𝒢.exists_isCompact_le
  set ε₁ : ℝ := min rK (4 * 𝒢.C ^ 3)⁻¹ with hε₁_def
  have hε₁ : 0 < ε₁ := lt_min hrK (by positivity)
  have hε₁C : 𝒢.C * ε₁ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    calc 𝒢.C * ε₁ ≤ 𝒢.C * (4 * 𝒢.C ^ 3)⁻¹ := by gcongr; exact min_le_right _ _
      _ = (4 * 𝒢.C ^ 2)⁻¹ := by field_simp
  have hε₁4 : ε₁ ≤ (4 * 𝒢.C ^ 2)⁻¹ := le_trans (le_mul_of_one_le_left hε₁.le hC1) hε₁C
  have hε₁2 : ε₁ ≤ (2 * 𝒢.C ^ 2)⁻¹ := hε₁4.trans (inv_anti₀ (by positivity) (by nlinarith))
  set M : ℕ → ℕ := fun n => ⌊ε₁ / 𝒢.N (k n)⌋₊ with hM_def
  have hMtop : Tendsto M atTop atTop := by
    have h1 : Tendsto (fun n => 𝒢.N (k n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hk0, Eventually.of_forall hkpos⟩
    have h2 := (h1.inv_tendsto_nhdsGT_zero).const_mul_atTop hε₁
    refine tendsto_nat_floor_atTop.comp (h2.congr fun n => ?_)
    simp [div_eq_mul_inv]
  have hx : ∀ n, ∀ j ≤ M n, 𝒢.N (k n ^ j) ≤ ε₁ := fun n j hj => by
    have hfl := Nat.floor_le (div_nonneg hε₁.le (hkpos n).le : 0 ≤ ε₁ / 𝒢.N (k n))
    have hj' : (j : ℝ) ≤ M n := by exact_mod_cast hj
    calc 𝒢.N (k n ^ j) ≤ j * 𝒢.N (k n) := 𝒢.N_pow_le _ _
      _ ≤ (ε₁ / 𝒢.N (k n)) * 𝒢.N (k n) :=
          mul_le_mul_of_nonneg_right (hj'.trans hfl) (𝒢.nonneg _)
      _ = ε₁ := by field_simp [(hkpos n).ne']
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  obtain ⟨φ, hφlim, hφN⟩ := 𝒢.exists_ultralimit 𝒰 k M (hMtop.mono_left hU) hε₁2
    (𝒢.isCompact_setOf_le_of_le hKK (min_le_left _ _)) hx
  set Φ : LieAlg 𝒢 := ofOneParam φ with hΦ_def
  have hΦ : ‖Φ‖ ≤ 𝒢.C * ε₁ := norm_le_of_forall_abs fun t =>
    𝒢.N_le_of_isLip one_pos (fun s hs => hφN s (abs_le.1 hs)) t
  have hφ1 : Tendsto (fun n => k n ^ M n) (𝒰 : Filter ℕ) (𝓝 (φ 1)) := by
    have := hφlim 1 ⟨by norm_num, le_rfl⟩
    simpa only [one_mul, Int.floor_natCast, zpow_natCast] using this
  obtain ⟨δ, hδ, A, hA⟩ := 𝒢.dist_mul_add_le
  set A' := max A 0
  have hev1 : ∀ᶠ n in (𝒰 : Filter ℕ), 1 ≤ M n :=
    (hMtop.mono_left hU).eventually (eventually_ge_atTop 1)
  have hMr : Tendsto (fun n => 𝒢.C * ε₁ / (M n : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (hMtop.mono_left hU)).const_div_atTop _
  have hev2 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖ψ n‖ < min (r / 2) δ :=
    (hψ0.mono_left hU).eventually (gt_mem_nhds (lt_min (half_pos hr) hδ))
  have hev3 : ∀ᶠ n in (𝒰 : Filter ℕ), 𝒢.C * ε₁ / (M n : ℝ) < min (r / 2) δ :=
    hMr.eventually (gt_mem_nhds (lt_min (half_pos hr) hδ))
  have hbr : Tendsto (fun n => 2 * 𝒢.C * 𝒢.d (k n ^ M n) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁))
      (𝒰 : Filter ℕ) (𝓝 (2 * 𝒢.C * 𝒢.d (φ 1) (φ 1) + A' * 0 * (𝒢.C * ε₁))) :=
    (((𝒢.continuous_d_left (φ 1)).continuousAt.tendsto.comp hφ1).const_mul _).add
      (((hh0.mono_left hU).const_mul A').mul_const _)
  simp only [𝒢.d_self, mul_zero, zero_mul, add_zero] at hbr
  have hev4 : ∀ᶠ n in (𝒰 : Filter ℕ),
      2 * 𝒢.C * 𝒢.d (k n ^ M n) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁) < ε₁ / 2 :=
    hbr.eventually (gt_mem_nhds (half_pos hε₁))
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  set m : ℕ := M n with hm_def
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn1
  set Φm : LieAlg 𝒢 := (m : ℝ)⁻¹ • Φ with hΦm_def
  have hΦm : ‖Φm‖ ≤ 𝒢.C * ε₁ / m := by
    rw [hΦm_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div]
    gcongr
  set W : LieAlg 𝒢 := ψ n + Φm with hW_def
  have hWK : W ∈ K := by
    rw [hK_def, mem_closedBall_zero_iff]
    calc ‖W‖ ≤ ‖ψ n‖ + ‖Φm‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 2 := by
          gcongr
          · exact hn2.le.trans (min_le_left _ _)
          · exact hΦm.trans (hn3.le.trans (min_le_left _ _))
      _ = r := by ring
  have hmin' := (isMinOn_iff.1 (hψmin n)) W hWK
  have hi : 𝒢.d (g n) (h n * e Φm) = 𝒢.d (k n) (e Φm) := by rw [hgk n, 𝒢.d_mul_left]
  have heΦm : e Φm = φ (m : ℝ)⁻¹ := by
    show φ ((m : ℝ)⁻¹ * 1) = _; rw [mul_one]
  have hNeΦm : 𝒢.N (e Φm) ≤ 𝒢.C * ε₁ / m := (N_apply_one_le Φm).trans hΦm
  have hpow : e Φm ^ m = φ 1 := by
    rw [heΦm, ← OneParam.map_natCast_mul, mul_inv_cancel₀ hm0.ne']
  have hkm : (m : ℝ) * 𝒢.N (k n) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have hfl := Nat.floor_le (div_nonneg hε₁.le (hkpos n).le : 0 ≤ ε₁ / 𝒢.N (k n))
    calc (m : ℝ) * 𝒢.N (k n) ≤ (ε₁ / 𝒢.N (k n)) * 𝒢.N (k n) :=
          mul_le_mul_of_nonneg_right hfl (𝒢.nonneg _)
      _ = ε₁ := by field_simp [(hkpos n).ne']
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hε₁4
  have hΦmm : (m : ℝ) * 𝒢.N (e Φm) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    calc (m : ℝ) * 𝒢.N (e Φm) ≤ m * (𝒢.C * ε₁ / m) := by gcongr
      _ = 𝒢.C * ε₁ := by field_simp
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hε₁C
  have h16 := 𝒢.mul_d_le_d_pow hkm hΦmm
  rw [hpow] at h16
  have h22 := hA (toOneParam (ψ n)) (toOneParam Φm) fun t ht =>
    ⟨(N_apply_le (ψ n) t).trans (by
        have : |t| ≤ 1 := abs_le.2 ht
        calc ‖ψ n‖ * |t| ≤ ‖ψ n‖ * 1 := by gcongr
          _ ≤ δ := by rw [mul_one]; exact hn2.le.trans (min_le_right _ _)),
     (N_apply_le Φm t).trans (by
        have : |t| ≤ 1 := abs_le.2 ht
        calc ‖Φm‖ * |t| ≤ ‖Φm‖ * 1 := by gcongr
          _ ≤ δ := by rw [mul_one]; exact hΦm.trans (hn3.le.trans (min_le_right _ _)))⟩
  change 𝒢.d (h n * e Φm) (e W) ≤ A * 𝒢.N (h n) * 𝒢.N (e Φm) at h22
  have h22' : 𝒢.d (h n * e Φm) (e W) ≤ A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := by
    refine h22.trans ?_
    have h0 := 𝒢.nonneg (h n)
    have h0' := 𝒢.nonneg (e Φm)
    have hA' : 0 ≤ A' * 𝒢.N (h n) := mul_nonneg (le_max_right _ _) h0
    calc A * 𝒢.N (h n) * 𝒢.N (e Φm) ≤ A' * 𝒢.N (h n) * 𝒢.N (e Φm) := by
          gcongr; exact le_max_left _ _
      _ ≤ A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := mul_le_mul_of_nonneg_left hNeΦm hA'
  have hupper : 𝒢.d (g n) (e W) < ε₁ / (2 * m) := by
    have t := 𝒢.d_triangle (g n) (h n * e Φm) (e W)
    rw [hi] at t
    have hd : 𝒢.d (k n) (e Φm) ≤ 2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) / m := by
      rw [le_div_iff₀ hm0]; linarith
    have : 𝒢.d (g n) (e W) ≤
        (2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁)) / m := by
      have e1 : (2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁)) / m =
          2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) / m + A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := by ring
      rw [e1]; linarith
    calc 𝒢.d (g n) (e W) ≤ _ := this
      _ < (ε₁ / 2) / m := by gcongr
      _ = ε₁ / (2 * m) := by ring
  have hlower : ε₁ / (2 * m) ≤ 𝒢.d (g n) (e (ψ n)) := by
    rw [← hkd n]
    have hlt : ε₁ / 𝒢.N (k n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hn1
    rw [div_lt_iff₀ (hkpos n)] at hlt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hkpos n]
  linarith
theorem image_closedBall_mem_nhds {r : ℝ} (hr : 0 < r) :
    (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 r ∈ 𝓝 (1 : G) := by
  have hC := 𝒢.C_pos
  refine Filter.mem_of_superset (image_closedBall_mem_nhds_aux (lt_min hr (by positivity))
    (min_le_right r (8 * 𝒢.C ^ 2)⁻¹)) ?_
  exact Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
theorem injOn_exp {r : ℝ} (hr : r ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    Set.InjOn (fun X : LieAlg 𝒢 => X 1) (Metric.closedBall 0 r) := by
  intro X hX Y hY hXY
  have hX' : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 hX).trans hr
  have hY' : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 hY).trans hr
  have := norm_sub_le_d hX' hY'
  simp only at hXY
  rw [hXY, 𝒢.d_self, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem exists_chart_radius : ∃ r₁ > 0, ∃ ρ₀ > 0, 2 * r₁ ≤ ρ₀ ∧ 2 * r₁ ≤ (8 * 𝒢.C ^ 2)⁻¹ ∧
    {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹ := by
  have hC := 𝒢.C_pos
  obtain ⟨ρ₀, hρ₀, hsub⟩ := 𝒢.small_subset _ (image_closedBall_mem_nhds (𝒢 := 𝒢)
    (by positivity : (0 : ℝ) < (8 * 𝒢.C ^ 2)⁻¹))
  refine ⟨min ρ₀ (8 * 𝒢.C ^ 2)⁻¹ / 2, by positivity, ρ₀, hρ₀, ?_, ?_, hsub⟩
  · linarith [min_le_left ρ₀ (8 * 𝒢.C ^ 2)⁻¹]
  · linarith [min_le_right ρ₀ (8 * 𝒢.C ^ 2)⁻¹]
theorem isOpen_image_exp {r₁ ρ₀ : ℝ} (h2ρ : 2 * r₁ ≤ ρ₀) (h2r : 2 * r₁ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hρ : {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹)
    {V : Set (LieAlg 𝒢)} (hV : V ⊆ Metric.ball 0 r₁) (hVo : IsOpen V) :
    IsOpen ((fun X : LieAlg 𝒢 => X 1) '' V) := by
  have hC := 𝒢.C_pos
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X₀, hX₀V, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo X₀ hX₀V
  have hX₀ : ‖X₀‖ < r₁ := mem_ball_zero_iff.1 (hV hX₀V)
  have hr₁ : 0 < r₁ := lt_of_le_of_lt (norm_nonneg _) hX₀
  set σ : ℝ := min (ε / (8 * 𝒢.C)) (r₁ / 2) with hσ_def
  have hσ : 0 < σ := lt_min (by positivity) (half_pos hr₁)
  have hnb : (fun z => X₀ 1 * z) '' ((fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 σ) ∈
      𝓝 (X₀ 1) := by
    rw [← map_mul_left_nhds_one]
    exact image_mem_map (image_closedBall_mem_nhds hσ)
  refine Filter.mem_of_superset hnb ?_
  rintro _ ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
  have hZσ : ‖Z‖ ≤ σ := mem_closedBall_zero_iff.1 hZ
  have hNg : 𝒢.N (X₀ 1 * Z 1) < ρ₀ := by
    have h1 := 𝒢.mul_le (X₀ 1) (Z 1)
    have h2 := N_apply_one_le X₀
    have h3 := N_apply_one_le Z
    have h4 : σ ≤ r₁ / 2 := min_le_right _ _
    linarith
  obtain ⟨W, hW, hWg⟩ := hρ hNg
  refine ⟨W, hball ?_, hWg⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hW' : ‖W‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := mem_closedBall_zero_iff.1 hW
  have hX₀' : ‖X₀‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by linarith
  have := norm_sub_le_d hW' hX₀'
  simp only at hWg
  rw [hWg, 𝒢.d_mul_self] at this
  have h3 := N_apply_one_le Z
  have h5 : σ ≤ ε / (8 * 𝒢.C) := min_le_left _ _
  calc ‖W - X₀‖ ≤ 4 * 𝒢.C * 𝒢.N (Z 1) := this
    _ ≤ 4 * 𝒢.C * (ε / (8 * 𝒢.C)) := by gcongr; linarith
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε
variable (𝒢) in
def chartRadius : ℝ := Classical.choose (exists_chart_radius (𝒢 := 𝒢))
theorem chartRadius_spec : 0 < chartRadius 𝒢 ∧ ∃ ρ₀ > 0, 2 * chartRadius 𝒢 ≤ ρ₀ ∧
    2 * chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ ∧
    {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹ :=
  Classical.choose_spec (exists_chart_radius (𝒢 := 𝒢))
theorem chartRadius_pos : 0 < chartRadius 𝒢 := chartRadius_spec.1
theorem two_mul_chartRadius_le : 2 * chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ :=
  chartRadius_spec.2.choose_spec.2.2.1
theorem chartRadius_le : chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
  linarith [two_mul_chartRadius_le (𝒢 := 𝒢), chartRadius_pos (𝒢 := 𝒢)]
variable (𝒢) in
def expChart : OpenPartialHomeomorph (LieAlg 𝒢) G :=
  LocalExpStructure.chartOfInjOn (fun X : LieAlg 𝒢 => X 1) continuous_exp Metric.isOpen_ball
    ((injOn_exp chartRadius_le).mono Metric.ball_subset_closedBall)
    fun _ hV hVo => by
      obtain ⟨-, ρ₀, -, h2ρ, h2r, hρ⟩ := chartRadius_spec (𝒢 := 𝒢)
      exact isOpen_image_exp h2ρ h2r hρ hV hVo
@[simp] theorem coe_expChart : ⇑(expChart 𝒢) = fun X : LieAlg 𝒢 => X 1 := rfl
@[simp] theorem expChart_source : (expChart 𝒢).source = Metric.ball 0 (chartRadius 𝒢) := rfl
@[simp] theorem expChart_target :
    (expChart 𝒢).target = (fun X : LieAlg 𝒢 => X 1) '' Metric.ball 0 (chartRadius 𝒢) := rfl
theorem exp_c11 : ∃ δ > 0, ∃ K : ℝ, ∀ X Y : LieAlg 𝒢, ‖X‖ < δ → ‖Y‖ < δ →
    X 1 * Y 1 ∈ (expChart 𝒢).target ∧
      ‖(expChart 𝒢).symm (X 1 * Y 1) - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖ := by
  have hC := 𝒢.C_pos
  have hr₁ := chartRadius_pos (𝒢 := 𝒢)
  have hr₁8 := chartRadius_le (𝒢 := 𝒢)
  obtain ⟨δ₂₂, hδ₂₂, A, hA⟩ := 𝒢.dist_mul_add_le
  set A' := max A 0
  have htarget : (expChart 𝒢).target ∈ 𝓝 (1 : G) := by
    refine (expChart 𝒢).open_target.mem_nhds ?_
    exact ⟨0, Metric.mem_ball_self hr₁, rfl⟩
  obtain ⟨ρ₁, hρ₁, hsub⟩ := 𝒢.small_subset _ htarget
  set δ : ℝ := min (chartRadius 𝒢 / 2) (min (ρ₁ / 2) δ₂₂) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hr₁) (lt_min (half_pos hρ₁) hδ₂₂)
  have hδ1 : δ ≤ chartRadius 𝒢 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₂₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, 4 * 𝒢.C * A', fun X Y hX hY => ?_⟩
  have hmem : X 1 * Y 1 ∈ (expChart 𝒢).target := by
    refine hsub ?_
    show 𝒢.N (X 1 * Y 1) < ρ₁
    have := 𝒢.mul_le (X 1) (Y 1)
    linarith [N_apply_one_le X, N_apply_one_le Y]
  refine ⟨hmem, ?_⟩
  set W := (expChart 𝒢).symm (X 1 * Y 1) with hW_def
  have hWs : W ∈ (expChart 𝒢).source := (expChart 𝒢).map_target hmem
  have hWe : W 1 = X 1 * Y 1 := (expChart 𝒢).right_inv hmem
  have hW8 : ‖W‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ :=
    (mem_ball_zero_iff.1 hWs).le.trans hr₁8
  have hXY8 : ‖X + Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    have := norm_add_le X Y; linarith
  have hb := norm_sub_le_d hW8 hXY8
  rw [hWe] at hb
  have h22 := hA (toOneParam X) (toOneParam Y) fun t ht =>
    ⟨(N_apply_le X t).trans (by
        calc ‖X‖ * |t| ≤ ‖X‖ * 1 := by gcongr; exact abs_le.2 ht
          _ ≤ δ₂₂ := by linarith),
     (N_apply_le Y t).trans (by
        calc ‖Y‖ * |t| ≤ ‖Y‖ * 1 := by gcongr; exact abs_le.2 ht
          _ ≤ δ₂₂ := by linarith)⟩
  change 𝒢.d (X 1 * Y 1) ((X + Y) 1) ≤ A * 𝒢.N (X 1) * 𝒢.N (Y 1) at h22
  have h22' : 𝒢.d (X 1 * Y 1) ((X + Y) 1) ≤ A' * ‖X‖ * ‖Y‖ := by
    refine h22.trans ?_
    have h0 := 𝒢.nonneg (X 1)
    have h0' := 𝒢.nonneg (Y 1)
    calc A * 𝒢.N (X 1) * 𝒢.N (Y 1) ≤ A' * 𝒢.N (X 1) * 𝒢.N (Y 1) := by
          gcongr; exact le_max_left _ _
      _ ≤ A' * ‖X‖ * ‖Y‖ := by
          have hA' : 0 ≤ A' := le_max_right _ _
          gcongr
          · exact N_apply_one_le X
          · exact N_apply_one_le Y
  calc ‖W - (X + Y)‖ ≤ 4 * 𝒢.C * 𝒢.d (X 1 * Y 1) ((X + Y) 1) := hb
    _ ≤ 4 * 𝒢.C * (A' * ‖X‖ * ‖Y‖) := by gcongr
    _ = 4 * 𝒢.C * A' * ‖X‖ * ‖Y‖ := by ring
variable (𝒢) in
def localExpStructure : LocalExpStructure G (LieAlg 𝒢) where
  exp X := X 1
  continuous_exp := continuous_exp
  exp_add_smul X s t := by
    simp only [smul_apply, mul_one]
    exact LieAlg.map_add X s t
  chart := expChart 𝒢
  chart_coe := rfl
  zero_mem_source := Metric.mem_ball_self chartRadius_pos
  c11 := exp_c11
  conj g := ⟨LinearMap.toContinuousLinearMap (conj g), fun X => by
    simp [conj_apply]⟩
@[simp] theorem localExpStructure_exp (X : LieAlg 𝒢) : (localExpStructure 𝒢).exp X = X 1 := rfl
end LieAlg
namespace GleasonNorm
theorem exists_localExpStructure [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (𝒢 : GleasonNorm G) : ∃ d : ℕ, Nonempty (LocalExpStructure G (EuclideanSpace ℝ (Fin d))) :=
  ⟨Module.finrank ℝ (LieAlg 𝒢), ⟨(LieAlg.localExpStructure 𝒢).transport
    (ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm)⟩⟩
end GleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
theorem analytic_mu {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : ℕ} (S : HSFormal.GY.LocalExpStructure G (EuclideanSpace ℝ (Fin n))) :
    AnalyticAt ℝ S.mu.uncurry (0,0) := by
  have pq : ∀ᶠ g in 𝓝 (1:G), S.exp (S.chart.symm g) = g := by
    filter_upwards [S.chart.open_target.mem_nhds S.one_mem_target] with g hg
    exact S.exp_symm hg
  have qp : ∀ᶠ v in 𝓝 0, S.chart.symm (S.exp v) = v := by
    filter_upwards [S.source_mem_nhds] with v hv
    exact S.symm_exp hv
  obtain ⟨ρ,hρ,_,hd⟩ := S.exists_hasFDerivAt_mu_zero
  apply analyticAt_product_of_logarithmic_derivative S.exp S.chart.symm S.exp_zero S.symm_one
    S.continuous_exp.continuousAt (S.chart.continuousAt_symm S.one_mem_target) pq qp S.exp_add_smul S.ad
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hρ] with x hx
  have d := hd x (mem_ball_zero_iff.mp hx)
  simpa only [HSFormal.GY.LocalExpStructure.mu, HSFormal.GY.LocalExpStructure.Gam, S.Gop_eq_dexp] using! d
theorem admits_of_noSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (h : HSFormal.NoSmallSubgroups G) :
    AdmitsLieGroupStructure G := by
  obtain ⟨w⟩ := HSFormal.GY.nonempty_weakGleasonNorm h
  obtain ⟨g⟩ := w.nonempty_gleasonNorm
  obtain ⟨n,⟨S⟩⟩ := g.exists_localExpStructure
  exact admits_of_analytic_mu S (analytic_mu S)
end AlmostConnected.Recognition
end
end
end

section
noncomputable section
namespace Hilbert5H1
open Metric Set Filter Topology BoundedContinuousFunction intervalIntegral
open scoped RealInnerProductSpace Classical
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
structure LocalMetric (n : ℕ) where
  a₀ : Euc n
  r₁ : ℝ
  hr₁ : 0 < r₁
  g : Euc n → Fin n → Fin n → ℝ
  hg_smooth : ∀ i j, ContDiffOn ℝ 3 (fun y => g y i j) (ball a₀ r₁)
  hg_symm : ∀ y ∈ ball a₀ r₁, ∀ i j, g y i j = g y j i
  hg_pos : ∀ y ∈ ball a₀ r₁, ∀ v : Euc n, v ≠ 0 →
    0 < ∑ i, ∑ j, g y i j * v.ofLp i * v.ofLp j
namespace LocalMetric
variable {n : ℕ} (M : LocalMetric n)
def e (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)
def inner (y u v : Euc n) : ℝ :=
  ∑ i, ∑ j, M.g y i j * u.ofLp i * v.ofLp j
lemma inner_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    M.inner y u v = M.inner y v u := by
  simp only [inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [M.hg_symm y hy i j]; ring
lemma inner_pos {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) {v : Euc n} (hv : v ≠ 0) :
    0 < M.inner y v v := M.hg_pos y hy v hv
lemma inner_nonneg {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (v : Euc n) :
    0 ≤ M.inner y v v := by
  by_cases hv : v = 0
  · subst hv; simp [inner]
  · exact (M.inner_pos hy hv).le
lemma inner_add_left (y u₁ u₂ v : Euc n) :
    M.inner y (u₁ + u₂) v = M.inner y u₁ v + M.inner y u₂ v := by
  simp only [inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring
lemma inner_add_right (y u v₁ v₂ : Euc n) :
    M.inner y u (v₁ + v₂) = M.inner y u v₁ + M.inner y u v₂ := by
  simp only [inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring
lemma inner_smul_left (y : Euc n) (c : ℝ) (u v : Euc n) :
    M.inner y (c • u) v = c * M.inner y u v := by
  simp only [inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring
lemma inner_smul_right (y : Euc n) (c : ℝ) (u v : Euc n) :
    M.inner y u (c • v) = c * M.inner y u v := by
  simp only [inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring
lemma inner_sub_left (y u₁ u₂ v : Euc n) :
    M.inner y (u₁ - u₂) v = M.inner y u₁ v - M.inner y u₂ v := by
  rw [sub_eq_add_neg, M.inner_add_left, ← neg_one_smul ℝ u₂, M.inner_smul_left]; ring
lemma inner_sub_right (y u v₁ v₂ : Euc n) :
    M.inner y u (v₁ - v₂) = M.inner y u v₁ - M.inner y u v₂ := by
  rw [sub_eq_add_neg, M.inner_add_right, ← neg_one_smul ℝ v₂, M.inner_smul_right]; ring
lemma inner_neg_left (y u v : Euc n) : M.inner y (-u) v = -M.inner y u v := by
  rw [← neg_one_smul ℝ u, M.inner_smul_left]; ring
lemma inner_neg_right (y u v : Euc n) : M.inner y u (-v) = -M.inner y u v := by
  rw [← neg_one_smul ℝ v, M.inner_smul_right]; ring
lemma inner_zero_left (y v : Euc n) : M.inner y 0 v = 0 := by simp [inner]
lemma inner_zero_right (y u : Euc n) : M.inner y u 0 = 0 := by simp [inner]
lemma inner_sum_left {ι : Type*} (s : Finset ι) (y : Euc n) (f : ι → Euc n) (v : Euc n) :
    M.inner y (∑ k ∈ s, f k) v = ∑ k ∈ s, M.inner y (f k) v := by
  induction s using Finset.induction_on with
  | empty => simp [M.inner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, M.inner_add_left, ih, Finset.sum_insert ha]
lemma inner_cauchy_schwarz {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    (M.inner y u v) ^ 2 ≤ M.inner y u u * M.inner y v v := by
  by_cases hu : M.inner y u u = 0
  · have hu0 : u = 0 := by
      by_contra hne; linarith [M.inner_pos hy hne]
    subst hu0; simp [inner]
  · have hpos : 0 < M.inner y u u := lt_of_le_of_ne (M.inner_nonneg hy u) (Ne.symm hu)
    let c : ℝ := M.inner y u v / M.inner y u u
    have h0 := M.inner_nonneg hy (v - c • u)
    rw [M.inner_sub_left, M.inner_sub_right, M.inner_sub_right, M.inner_smul_left,
      M.inner_smul_right, M.inner_smul_left, M.inner_smul_right, M.inner_symm hy v u] at h0
    have hkey : M.inner y v v - c * M.inner y u v - (c * M.inner y u v - c * (c * M.inner y u u)) =
        (M.inner y u u * M.inner y v v - (M.inner y u v) ^ 2) / M.inner y u u := by
      simp only [c]; field_simp [hpos.ne']; ring
    rw [hkey, div_nonneg_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
def gnorm (y v : Euc n) : ℝ := Real.sqrt (M.inner y v v)
lemma gnorm_nonneg (y v : Euc n) : 0 ≤ M.gnorm y v := Real.sqrt_nonneg _
lemma gnorm_sq {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (v : Euc n) :
    (M.gnorm y v) ^ 2 = M.inner y v v :=
  Real.sq_sqrt (M.inner_nonneg hy v)
lemma gnorm_zero (y : Euc n) : M.gnorm y 0 = 0 := by simp [gnorm, inner]
lemma inner_le_gnorm_mul {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    |M.inner y u v| ≤ M.gnorm y u * M.gnorm y v := by
  have hsq : |M.inner y u v| ^ 2 ≤ (M.gnorm y u * M.gnorm y v) ^ 2 := by
    rw [sq_abs, mul_pow, M.gnorm_sq hy, M.gnorm_sq hy]
    exact M.inner_cauchy_schwarz hy u v
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (M.gnorm_nonneg _ _) (M.gnorm_nonneg _ _))).mp hsq
lemma exists_metric_bounds (hn : 0 < n) {r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂_lt : r₂ < M.r₁) :
    ∃ m_g > 0, ∃ M_g > 0, ∃ L_g ≥ 0,
      (∀ y ∈ closedBall M.a₀ r₂, ∀ v : Euc n,
        m_g * ‖v‖ ≤ M.gnorm y v ∧ M.gnorm y v ≤ M_g * ‖v‖) ∧
      (∀ y₁ ∈ closedBall M.a₀ r₂, ∀ y₂ ∈ closedBall M.a₀ r₂, ∀ u v : Euc n,
        |M.inner y₁ u v - M.inner y₂ u v| ≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖) := by
  have hsub : closedBall M.a₀ r₂ ⊆ ball M.a₀ M.r₁ := Metric.closedBall_subset_ball hr₂_lt
  have hK : IsCompact (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne : (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1).Nonempty := by
    refine ⟨(M.a₀, e ⟨0, hn⟩), mem_closedBall_self hr₂.le, ?_⟩
    simp [e]
  have hcont : ContinuousOn (fun p : Euc n × Euc n => M.inner p.1 p.2 p.2)
      (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have hg : ContinuousOn (fun p : Euc n × Euc n => M.g p.1 i j) (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
      (M.hg_smooth i j).continuousOn.comp continuousOn_fst fun p hp => hsub hp.1
    have hvi : ContinuousOn (fun p : Euc n × Euc n => p.2.ofLp i) (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hvj : ContinuousOn (fun p : Euc n × Euc n => p.2.ofLp j) (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    exact (hg.mul hvi).mul hvj
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hK.exists_isMaxOn hne hcont
  have hmin_pos : 0 < M.inner p_min.1 p_min.2 p_min.2 := by
    have hv0 : p_min.2 ≠ 0 := by
      intro h0; have h1 : ‖p_min.2‖ = 1 := by simpa [mem_sphere] using hp_min_mem.2
      rw [h0, norm_zero] at h1; norm_num at h1
    exact M.inner_pos (hsub hp_min_mem.1) hv0
  have hmax_pos : 0 < M.inner p_max.1 p_max.2 p_max.2 := lt_of_lt_of_le hmin_pos (hp_max hp_min_mem)
  let m_g : ℝ := Real.sqrt (M.inner p_min.1 p_min.2 p_min.2)
  let M_g : ℝ := Real.sqrt (M.inner p_max.1 p_max.2 p_max.2)
  have hm_pos : 0 < m_g := Real.sqrt_pos.mpr hmin_pos
  have hM_pos : 0 < M_g := Real.sqrt_pos.mpr hmax_pos
  have hbounds : ∀ y ∈ closedBall M.a₀ r₂, ∀ v : Euc n,
      m_g * ‖v‖ ≤ M.gnorm y v ∧ M.gnorm y v ≤ M_g * ‖v‖ := by
    intro y hy v
    by_cases hv : v = 0
    · subst hv; simp [gnorm, inner]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Euc n := ‖v‖⁻¹ • v
      have hu_sph : u ∈ sphere (0 : Euc n) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hscale : M.inner y v v = ‖v‖ ^ 2 * M.inner y u u := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
        conv_lhs => rw [hv_eq]
        rw [M.inner_smul_left, M.inner_smul_right]; ring
      have hlo : m_g ^ 2 ≤ M.inner y u u := by
        dsimp only [m_g]; rw [Real.sq_sqrt hmin_pos.le]
        exact isMinOn_iff.mp hp_min (y, u) ⟨hy, hu_sph⟩
      have hhi : M.inner y u u ≤ M_g ^ 2 := by
        dsimp only [M_g]; rw [Real.sq_sqrt hmax_pos.le]
        exact isMaxOn_iff.mp hp_max (y, u) ⟨hy, hu_sph⟩
      constructor
      · have hsq : (m_g * ‖v‖) ^ 2 ≤ (M.gnorm y v) ^ 2 := by
          rw [M.gnorm_sq (hsub hy), hscale, mul_pow, mul_comm (m_g ^ 2)]
          exact mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖v‖)
        exact (sq_le_sq₀ (mul_nonneg hm_pos.le hnv.le) (M.gnorm_nonneg _ _)).mp hsq
      · have hsq : (M.gnorm y v) ^ 2 ≤ (M_g * ‖v‖) ^ 2 := by
          rw [M.gnorm_sq (hsub hy), hscale, mul_pow, mul_comm (M_g ^ 2)]
          exact mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖v‖)
        exact (sq_le_sq₀ (M.gnorm_nonneg _ _) (mul_nonneg hM_pos.le hnv.le)).mp hsq
  have hlip_ij : ∀ i j : Fin n, ∃ L ≥ 0, ∀ y₁ ∈ closedBall M.a₀ r₂, ∀ y₂ ∈ closedBall M.a₀ r₂,
      |M.g y₁ i j - M.g y₂ i j| ≤ L * ‖y₁ - y₂‖ := by
    intro i j
    have hfd_cont : ContinuousOn (fun y => ‖fderiv ℝ (fun z => M.g z i j) y‖) (closedBall M.a₀ r₂) := by
      have hfd : ContDiffOn ℝ 2 (fun y => fderivWithin ℝ (fun z => M.g z i j) (ball M.a₀ M.r₁) y)
          (ball M.a₀ M.r₁) :=
        (M.hg_smooth i j).fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
      have hcongr : ContinuousOn (fun y => fderiv ℝ (fun z => M.g z i j) y) (closedBall M.a₀ r₂) :=
        (hfd.congr fun y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm).continuousOn.mono hsub
      exact continuous_norm.comp_continuousOn hcongr
    obtain ⟨y_m, hy_m, hmax_fd⟩ := (isCompact_closedBall M.a₀ r₂).exists_isMaxOn
      ⟨M.a₀, mem_closedBall_self hr₂.le⟩ hfd_cont
    refine ⟨‖fderiv ℝ (fun z => M.g z i j) y_m‖, norm_nonneg _, fun y₁ hy₁ y₂ hy₂ => ?_⟩
    have hderiv : ∀ y ∈ closedBall M.a₀ r₂,
        HasFDerivWithinAt (fun z => M.g z i j) (fderiv ℝ (fun z => M.g z i j) y) (closedBall M.a₀ r₂) y :=
      fun y hy =>
        (((M.hg_smooth i j).contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ y ∈ closedBall M.a₀ r₂, ‖fderiv ℝ (fun z => M.g z i j) y‖ ≤ ‖fderiv ℝ (fun z => M.g z i j) y_m‖ :=
      fun y hy => hmax_fd hy
    simpa [Real.norm_eq_abs] using
      (convex_closedBall M.a₀ r₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hy₂ hy₁
  choose Lij hLij_nn hLij_bd using hlip_ij
  let L_g : ℝ := ∑ i : Fin n, ∑ j : Fin n, Lij i j
  have hLg_nn : 0 ≤ L_g := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hLij_nn i j
  refine ⟨m_g, hm_pos, M_g, hM_pos, L_g, hLg_nn, hbounds, fun y₁ hy₁ y₂ hy₂ u v => ?_⟩
  have hdiff : M.inner y₁ u v - M.inner y₂ u v =
      ∑ i, ∑ j, (M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j := by
    simp only [inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i, ∑ j, (M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j|
      ≤ ∑ i, |∑ j, (M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (Lij i j * ‖y₁ - y₂‖) * ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hui : |u.ofLp i| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        have hvj : |v.ofLp j| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul (mul_le_mul (hLij_bd i j y₁ hy₁ y₂ hy₂) hui (abs_nonneg _)
          (mul_nonneg (hLij_nn i j) (norm_nonneg _))) hvj (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hLij_nn i j) (norm_nonneg _)) (norm_nonneg _))
    _ = L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖ := by
        simp only [L_g, Finset.sum_mul]
def mat (y : Euc n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (M.g y)
lemma mat_det_ne_zero {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) :
    (M.mat y).det ≠ 0 := by
  intro hdet
  have hker : ∃ v : Fin n → ℝ, v ≠ 0 ∧ (M.mat y).mulVec v = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (Matrix.toLin' (M.mat y)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      exact h v hv0 hv
    have hbij : Function.Bijective (Matrix.toLin' (M.mat y)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let hlin := LinearEquiv.ofBijective _ hbij
    have hcomp : (Matrix.toLin' (M.mat y)).comp hlin.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => hlin.apply_symm_apply v
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id, LinearMap.det_toLin', hdet, zero_mul] at h1
    exact zero_ne_one h1
  rcases hker with ⟨v, hv0, hmul⟩
  let u : Euc n := WithLp.toLp 2 v
  have hu0 : u ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
  have hpos := M.inner_pos hy hu0
  have hzero : M.inner y u u = 0 := by
    change ∑ i, ∑ j, M.g y i j * v i * v j = 0
    have h1 : ∀ i, ∑ j, M.g y i j * v j = 0 := fun i => congrFun hmul i
    calc ∑ i, ∑ j, M.g y i j * v i * v j
        = ∑ i, v i * (∑ j, M.g y i j * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [h1]
  linarith
def matInv (y : Euc n) : Matrix (Fin n) (Fin n) ℝ := (M.mat y)⁻¹
lemma mat_mul_inv {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (i j : Fin n) :
    ∑ k, M.g y i k * M.matInv y k j = if i = j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv (M.mat y) (M.mat_det_ne_zero hy).isUnit
  have hij := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, mat, matInv, Matrix.one_apply] using hij
private lemma contDiffOn_finset_prod {ι : Type*} {s : Finset ι} {k : ℕ}
    {f : ι → Euc n → ℝ} {S : Set (Euc n)}
    (hf : ∀ i ∈ s, ContDiffOn ℝ k (f i) S) :
    ContDiffOn ℝ k (fun y => ∏ i ∈ s, f i y) S := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma det_contDiffOn {k : ℕ} (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ k (fun y => A y i j) (ball M.a₀ M.r₁)) :
    ContDiffOn ℝ k (fun y => (A y).det) (ball M.a₀ M.r₁) := by
  have heq : (fun y => (A y).det) = fun y => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A y (σ i) i := by
    ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_finset_prod fun i _ => hA (σ i) i
lemma matInv_contDiffOn (l k : Fin n) :
    ContDiffOn ℝ 3 (fun y => M.matInv y l k) (ball M.a₀ M.r₁) := by
  have hdet : ContDiffOn ℝ 3 (fun y => (M.mat y).det) (ball M.a₀ M.r₁) :=
    M.det_contDiffOn M.mat M.hg_smooth
  have hadj : ContDiffOn ℝ 3 (fun y => (M.mat y).adjugate l k) (ball M.a₀ M.r₁) := by
    have heq : (fun y => (M.mat y).adjugate l k) =
        fun y => ((M.mat y).updateRow k (Pi.single l (1 : ℝ))).det := by
      ext y; exact Matrix.adjugate_apply (M.mat y) l k
    rw [heq]
    refine M.det_contDiffOn _ fun i j => ?_
    by_cases hik : i = k
    · subst hik; simp [Matrix.updateRow_self]; exact contDiffOn_const
    · simp [Matrix.updateRow_ne hik]; exact M.hg_smooth i j
  have hinv_eq : (fun y => M.matInv y l k) = fun y => (M.mat y).det⁻¹ * (M.mat y).adjugate l k := by
    ext y; simp [matInv, Matrix.inv_def]
  rw [hinv_eq]
  exact (hdet.inv fun y hy => M.mat_det_ne_zero hy).mul hadj
def dg (y : Euc n) (k i j : Fin n) : ℝ :=
  fderiv ℝ (fun z => M.g z i j) y (e k)
lemma dg_contDiffOn (k i j : Fin n) :
    ContDiffOn ℝ 2 (fun y => M.dg y k i j) (ball M.a₀ M.r₁) := by
  have hfd : ContDiffOn ℝ 2 (fun y => fderivWithin ℝ (fun z => M.g z i j) (ball M.a₀ M.r₁) y)
      (ball M.a₀ M.r₁) :=
    (M.hg_smooth i j).fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
  have hcongr : ContDiffOn ℝ 2 (fun y => fderiv ℝ (fun z => M.g z i j) y) (ball M.a₀ M.r₁) :=
    hfd.congr fun y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn hcongr
lemma dg_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (k i j : Fin n) :
    M.dg y k i j = M.dg y k j i := by
  have heq : (fun z => M.g z i j) =ᶠ[𝓝 y] (fun z => M.g z j i) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using M.hg_symm z hz i j
  simp only [dg, heq.fderiv_eq]
lemma fderiv_g_apply {y : Euc n} (i j : Fin n) (u : Euc n) :
    fderiv ℝ (fun z => M.g z i j) y u = ∑ k, M.dg y k i j * u.ofLp k := by
  have hu : u = ∑ k, u.ofLp k • e k := by
    ext m; simp [e, Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, dg, mul_comm]
def Γ (y : Euc n) (l i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, M.matInv y l k * (M.dg y i j k + M.dg y j i k - M.dg y k i j)
lemma Γ_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (l i j : Fin n) :
    M.Γ y l i j = M.Γ y l j i := by
  simp only [Γ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [M.dg_symm hy k i j]; ring
lemma Γ_contDiffOn (l i j : Fin n) :
    ContDiffOn ℝ 2 (fun y => M.Γ y l i j) (ball M.a₀ M.r₁) := by
  refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_)
  · exact (M.matInv_contDiffOn l k).of_le (by norm_num)
  · exact ((M.dg_contDiffOn i j k).add (M.dg_contDiffOn j i k)).sub (M.dg_contDiffOn k i j)
def ΓVec (y u v : Euc n) : Euc n :=
  WithLp.toLp 2 (fun l => ∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j)
lemma ΓVec_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    M.ΓVec y u v = M.ΓVec y v u := by
  ext l
  simp only [ΓVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [M.Γ_symm hy l i j]; ring
lemma ΓVec_smul (y : Euc n) (c : ℝ) (u v : Euc n) :
    M.ΓVec y (c • u) (c • v) = (c * c) • M.ΓVec y u v := by
  ext l
  simp only [ΓVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
lemma ΓVec_neg (y u v : Euc n) : M.ΓVec y (-u) (-v) = M.ΓVec y u v := by
  rw [← neg_one_smul ℝ u, ← neg_one_smul ℝ v, M.ΓVec_smul]; simp
lemma inner_ΓVec {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v w : Euc n) :
    M.inner y (M.ΓVec y u v) w =
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j * w.ofLp m := by
  simp only [inner, ΓVec]
  have h1 : ∀ m, ∑ l, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j := by
    intro m
    calc ∑ l, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j)
        = ∑ i, ∑ j, (∑ l, M.g y l m * M.Γ y l i j) * u.ofLp i * v.ofLp j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / 2 : ℝ) * ∑ i, ∑ j, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
            u.ofLp i * v.ofLp j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcol : ∑ l, M.g y l m * M.Γ y l i j =
                (1 / 2 : ℝ) * (M.dg y i j m + M.dg y j i m - M.dg y m i j) := by
              simp only [Γ]
              calc ∑ l, M.g y l m * ((1 / 2 : ℝ) * ∑ k, M.matInv y l k *
                      (M.dg y i j k + M.dg y j i k - M.dg y k i j))
                  = (1 / 2 : ℝ) * ∑ k, (∑ l, M.g y m l * M.matInv y l k) *
                      (M.dg y i j k + M.dg y j i k - M.dg y k i j) := by
                        simp_rw [Finset.mul_sum, Finset.sum_mul]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun l _ => ?_
                        rw [M.hg_symm y hy l m]; ring
                _ = (1 / 2 : ℝ) * (M.dg y i j m + M.dg y j i m - M.dg y m i j) := by
                      congr 1; simp_rw [M.mat_mul_inv hy]; simp
            rw [hcol]; ring
  calc ∑ l, ∑ m, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j) * w.ofLp m
      = ∑ m, (∑ l, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j)) * w.ofLp m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
    _ = ∑ m, ((1 / 2 : ℝ) * ∑ i, ∑ j, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
          u.ofLp i * v.ofLp j) * w.ofLp m := by
          refine Finset.sum_congr rfl fun m _ => by rw [h1 m]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
          u.ofLp i * v.ofLp j * w.ofLp m := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
lemma dG_eq_ΓVec {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v w : Euc n) :
    ∑ i, ∑ j, (fderiv ℝ (fun z => M.g z i j) y u) * v.ofLp i * w.ofLp j =
      M.inner y (M.ΓVec y u v) w + M.inner y v (M.ΓVec y u w) := by
  rw [M.inner_symm hy v (M.ΓVec y u w), M.inner_ΓVec hy u v w, M.inner_ΓVec hy u w v]
  have hswap : ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * w.ofLp j * v.ofLp m =
      ∑ i, ∑ j, ∑ m, (M.dg y i m j + M.dg y m i j - M.dg y j i m) *
        u.ofLp i * v.ofLp j * w.ofLp m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hswap]
  have hrhs : (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j * w.ofLp m +
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i m j + M.dg y m i j - M.dg y j i m) *
        u.ofLp i * v.ofLp j * w.ofLp m =
      ∑ i, ∑ j, ∑ m, M.dg y i j m * u.ofLp i * v.ofLp j * w.ofLp m := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [M.dg_symm hy i m j]; ring
  rw [hrhs]
  simp_rw [M.fderiv_g_apply, Finset.sum_mul]
  calc ∑ i, ∑ j, ∑ k, M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j
      = ∑ i, ∑ k, ∑ j, M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j :=
          Finset.sum_comm
lemma hasDerivAt_inner {γ u v : ℝ → Euc n} {t : ℝ} {γ' u' v' : Euc n}
    (hγm : γ t ∈ ball M.a₀ M.r₁)
    (hγ : HasDerivAt γ γ' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => M.inner (γ s) (u s) (v s))
      (M.inner (γ t) (u' + M.ΓVec (γ t) γ' (u t)) (v t) +
       M.inner (γ t) (u t) (v' + M.ΓVec (γ t) γ' (v t))) t := by
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s => (u s).ofLp i) (u'.ofLp i) t :=
    fun i => by simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hu
  have hcoordv : ∀ j : Fin n, HasDerivAt (fun s => (v s).ofLp j) (v'.ofLp j) t :=
    fun j => by simpa [Function.comp_def] using (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t hv
  have hterm : ∀ i j : Fin n,
      HasDerivAt (fun s => M.g (γ s) i j * (u s).ofLp i * (v s).ofLp j)
        ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
          M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
          M.g (γ t) i j * (u t).ofLp i * v'.ofLp j) t := by
    intro i j
    have hg_diff : HasFDerivAt (fun z => M.g z i j) (fderiv ℝ (fun z => M.g z i j) (γ t)) (γ t) :=
      ((M.hg_smooth i j).contDiffAt (isOpen_ball.mem_nhds hγm)).differentiableAt (by decide)
        |>.hasFDerivAt
    have hg_t : HasDerivAt (fun s => M.g (γ s) i j) (fderiv ℝ (fun z => M.g z i j) (γ t) γ') t :=
      hg_diff.comp_hasDerivAt t hγ
    have hprod := (hg_t.mul (hcoord i)).mul (hcoordv j)
    have hval : ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i +
        M.g (γ t) i j * u'.ofLp i) * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j =
      (fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
        M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j := by ring
    exact hval ▸ hprod
  have hsum : HasDerivAt (fun s => M.inner (γ s) (u s) (v s))
      (∑ i, ∑ j, ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
          M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
          M.g (γ t) i j * (u t).ofLp i * v'.ofLp j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  convert hsum using 1
  rw [M.inner_add_left, M.inner_add_right]
  have hsplit : ∑ i, ∑ j, ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
        M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j) =
      (∑ i, ∑ j, (fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j) +
      M.inner (γ t) u' (v t) + M.inner (γ t) (u t) v' := by
    simp only [inner, ← Finset.sum_add_distrib]
  rw [hsplit, M.dG_eq_ΓVec hγm γ' (u t) (v t)]
  ring
end LocalMetric
section GeodesicFlow
variable {n : ℕ}
abbrev I01 := Set.Icc (0 : ℝ) 1
abbrev PathOne (n : ℕ) := I01 →ᵇ Euc n
abbrev PathPair (n : ℕ) := I01 →ᵇ (Euc n × Euc n)
def proj01 (t : ℝ) : I01 := Set.projIcc 0 1 zero_le_one t
lemma continuous_proj01 : Continuous proj01 :=
  continuous_projIcc (h := zero_le_one)
def intFun (f : PathOne n) (t : ℝ) : Euc n :=
  ∫ s in (0 : ℝ)..t, f (proj01 s)
lemma intFun_hasDerivAt (f : PathOne n) (t : ℝ) :
    HasDerivAt (intFun f) (f (proj01 t)) t := by
  have hc : Continuous (fun s : ℝ => f (proj01 s)) := f.continuous.comp continuous_proj01
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
def intOp : PathOne n →L[ℝ] PathOne n :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        mkOfCompact ⟨fun t => intFun f t.1,
          (continuous_iff_continuousAt.mpr fun s => (intFun_hasDerivAt f s).continuousAt).comp
            continuous_subtype_val⟩
      map_add' := fun f g => BoundedContinuousFunction.ext fun t => by
        have hf : Continuous (fun s : ℝ => f (proj01 s)) := f.continuous.comp continuous_proj01
        have hg : Continuous (fun s : ℝ => g (proj01 s)) := g.continuous.comp continuous_proj01
        exact intervalIntegral.integral_add (hf.intervalIntegrable 0 t.1) (hg.intervalIntegrable 0 t.1)
      map_smul' := fun c f => BoundedContinuousFunction.ext fun t => by
        exact intervalIntegral.integral_smul c (fun s : ℝ => f (proj01 s)) }
    1 (fun f => by
      change ‖mkOfCompact (⟨fun t : I01 => intFun f t.1, _⟩ : C(I01, Euc n))‖ ≤ 1 * ‖f‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro t
      have hle : ∀ s ∈ Set.uIoc (0 : ℝ) t.1, ‖f (proj01 s)‖ ≤ ‖f‖ :=
        fun s _ => BoundedContinuousFunction.norm_coe_le_norm f (proj01 s)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
      have h2 : |t.1 - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
      calc ‖intFun f t.1‖ ≤ ‖f‖ * |t.1 - 0| := h1
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
        _ = ‖f‖ := mul_one _)
lemma intOp_apply (f : PathOne n) (t : I01) :
    intOp f t = intFun f t.1 := rfl
lemma intOp_apply_zero (f : PathOne n) :
    intOp f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  simp [intOp_apply, intFun]
def proj1L : PathPair n →L[ℝ] PathOne n :=
  LinearMap.mkContinuous
    { toFun := fun z => mkOfCompact ⟨fun t => (z t).1, continuous_fst.comp z.continuous⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun z => by
      change ‖mkOfCompact (⟨fun t : I01 => (z t).1, _⟩ : C(I01, Euc n))‖ ≤ 1 * ‖z‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg z)]
      intro t
      exact (norm_fst_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t))
def proj2L : PathPair n →L[ℝ] PathOne n :=
  LinearMap.mkContinuous
    { toFun := fun z => mkOfCompact ⟨fun t => (z t).2, continuous_snd.comp z.continuous⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun z => by
      change ‖mkOfCompact (⟨fun t : I01 => (z t).2, _⟩ : C(I01, Euc n))‖ ≤ 1 * ‖z‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg z)]
      intro t
      exact (norm_snd_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t))
def pairL : PathOne n × PathOne n →L[ℝ] PathPair n :=
  LinearMap.mkContinuous
    { toFun := fun p => mkOfCompact ⟨fun t => (p.1 t, p.2 t), p.1.continuous.prodMk p.2.continuous⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun p => by
      change ‖mkOfCompact (⟨fun t : I01 => (p.1 t, p.2 t), _⟩ : C(I01, Euc n × Euc n))‖ ≤ 1 * ‖p‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg p)]
      intro t
      exact max_le ((BoundedContinuousFunction.norm_coe_le_norm p.1 t).trans (le_max_left _ _))
        ((BoundedContinuousFunction.norm_coe_le_norm p.2 t).trans (le_max_right _ _)))
def constPairL : Euc n × Euc n →L[ℝ] PathPair n :=
  LinearMap.mkContinuous
    { toFun := fun p => BoundedContinuousFunction.const I01 p
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun p => by
      change ‖BoundedContinuousFunction.const I01 p‖ ≤ 1 * ‖p‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg p)]
      intro _; exact le_rfl)
def evalAtL (t : I01) : PathPair n →L[ℝ] Euc n × Euc n :=
  LinearMap.mkContinuous
    { toFun := fun z => z t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm z t)
def dpsi0Equiv : PathPair n ≃L[ℝ] PathPair n :=
  { toLinearEquiv :=
      { toFun := fun h => pairL (proj1L h - intOp (proj2L h), proj2L h)
        invFun := fun h => pairL (proj1L h + intOp (proj2L h), proj2L h)
        map_add' := fun h₁ h₂ => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h₁ t).1 + (h₂ t).1 - intOp (proj2L h₁ + proj2L h₂) t =
              ((h₁ t).1 - intOp (proj2L h₁) t) + ((h₂ t).1 - intOp (proj2L h₂) t)
            rw [map_add]; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; abel
          · rfl
        map_smul' := fun c h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change c • (h t).1 - intOp (c • proj2L h) t = c • ((h t).1 - intOp (proj2L h) t)
            rw [map_smul]; simp only [BoundedContinuousFunction.coe_smul, smul_sub]
          · rfl
        left_inv := fun h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h t).1 - intOp (proj2L h) t + intOp (proj2L h) t = (h t).1
            abel
          · rfl
        right_inv := fun h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h t).1 + intOp (proj2L h) t - intOp (proj2L h) t = (h t).1
            abel
          · rfl }
    continuous_toFun :=
      (pairL.comp ((proj1L - intOp.comp proj2L).prod proj2L)).continuous
    continuous_invFun :=
      (pairL.comp ((proj1L + intOp.comp proj2L).prod proj2L)).continuous }
namespace LocalMetric
variable (M : LocalMetric n)
def quadF (x : Euc n × Euc n) : Euc n := M.ΓVec x.1 x.2 x.2
lemma quadF_contDiffOn : ContDiffOn ℝ 2 M.quadF (ball M.a₀ M.r₁ ×ˢ univ) := by
  have hpi : ContDiffOn ℝ 2 (fun x : Euc n × Euc n =>
      fun l : Fin n => ∑ i, ∑ j, M.Γ x.1 l i j * x.2.ofLp i * x.2.ofLp j) (ball M.a₀ M.r₁ ×ˢ univ) := by
    rw [contDiffOn_pi]
    intro l
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hΓ : ContDiffOn ℝ 2 (fun x : Euc n × Euc n => M.Γ x.1 l i j) (ball M.a₀ M.r₁ ×ˢ univ) :=
      (M.Γ_contDiffOn l i j).comp contDiffOn_fst (fun x hx => hx.1)
    have hvi : ContDiffOn ℝ 2 (fun x : Euc n × Euc n => x.2.ofLp i) (ball M.a₀ M.r₁ ×ˢ univ) := by
      let piL : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (piL.contDiff.comp contDiff_snd).contDiffOn
    have hvj : ContDiffOn ℝ 2 (fun x : Euc n × Euc n => x.2.ofLp j) (ball M.a₀ M.r₁ ×ˢ univ) := by
      let pjL : Euc n →L[ℝ] ℝ := EuclideanSpace.proj j
      exact (pjL.contDiff.comp contDiff_snd).contDiffOn
    exact (hΓ.mul hvi).mul hvj
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp_contDiffOn hpi
def dquadF (x : Euc n × Euc n) : (Euc n × Euc n) →L[ℝ] Euc n :=
  fderiv ℝ M.quadF x
lemma dquadF_continuousOn : ContinuousOn M.dquadF (ball M.a₀ M.r₁ ×ˢ univ) := by
  have hopen : IsOpen (ball M.a₀ M.r₁ ×ˢ (univ : Set (Euc n))) := isOpen_ball.prod isOpen_univ
  have hfd : ContDiffOn ℝ 1 (fun x => fderivWithin ℝ M.quadF (ball M.a₀ M.r₁ ×ˢ univ) x)
      (ball M.a₀ M.r₁ ×ˢ univ) :=
    M.quadF_contDiffOn.fderivWithin hopen.uniqueDiffOn (by norm_num)
  have hcongr : ContDiffOn ℝ 1 M.dquadF (ball M.a₀ M.r₁ ×ˢ univ) :=
    hfd.congr fun x hx => (fderivWithin_of_isOpen hopen hx).symm
  exact hcongr.continuousOn
lemma dquadF_zero (p : Euc n) (hp : p ∈ ball M.a₀ M.r₁) :
    M.dquadF (p, 0) = 0 := by
  have hdist : 0 < M.r₁ - dist p M.a₀ := sub_pos.mpr hp
  set ρ : ℝ := (M.r₁ - dist p M.a₀) / 2 with hρ_def
  have hρ : 0 < ρ := half_pos hdist
  have hKsub : closedBall p ρ ⊆ ball M.a₀ M.r₁ := fun y hy => by
    show dist y M.a₀ < M.r₁
    have h1 : dist y p ≤ ρ := hy
    linarith [dist_triangle y p M.a₀, hρ_def]
  have hΓ_bd : ∀ l i j : Fin n, ∃ C ≥ 0, ∀ y ∈ closedBall p ρ, |M.Γ y l i j| ≤ C := by
    intro l i j
    have hc : ContinuousOn (fun y => |M.Γ y l i j|) (closedBall p ρ) :=
      continuous_abs.comp_continuousOn ((M.Γ_contDiffOn l i j).continuousOn.mono hKsub)
    obtain ⟨y₀, _, hmax⟩ := (isCompact_closedBall p ρ).exists_isMaxOn ⟨p, mem_closedBall_self hρ.le⟩ hc
    exact ⟨|M.Γ y₀ l i j|, abs_nonneg _, fun y hy => hmax hy⟩
  choose CΓ hCΓ_nn hCΓ_bd using hΓ_bd
  let K : ℝ := ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, CΓ l i j
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCΓ_nn l i j
  have hquad_le : ∀ y ∈ closedBall p ρ, ∀ w : Euc n, ‖M.quadF (y, w)‖ ≤ K * ‖w‖ ^ 2 := by
    intro y hy w
    have hcoord : ∀ l : Fin n, |(M.quadF (y, w)).ofLp l| ≤ (∑ i, ∑ j, CΓ l i j) * ‖w‖ ^ 2 := by
      intro l
      change |∑ i, ∑ j, M.Γ y l i j * w.ofLp i * w.ofLp j| ≤ _
      calc |∑ i, ∑ j, M.Γ y l i j * w.ofLp i * w.ofLp j|
          ≤ ∑ i, |∑ j, M.Γ y l i j * w.ofLp i * w.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |M.Γ y l i j * w.ofLp i * w.ofLp j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, CΓ l i j * ‖w‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, sq]
            have hwi : |w.ofLp i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
            have hwj : |w.ofLp j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
            have h1 := mul_le_mul (hCΓ_bd l i j y hy) hwi (abs_nonneg _) (hCΓ_nn l i j)
            have h2 := mul_le_mul h1 hwj (abs_nonneg _) (mul_nonneg (hCΓ_nn l i j) (norm_nonneg _))
            linarith
        _ = (∑ i, ∑ j, CΓ l i j) * ‖w‖ ^ 2 := by simp only [Finset.sum_mul]
    have hvec_exp : M.quadF (y, w) = ∑ l : Fin n, (M.quadF (y, w)).ofLp l • e l := by
      ext m; simp [e, Pi.single_apply]
    calc ‖M.quadF (y, w)‖
        = ‖∑ l : Fin n, (M.quadF (y, w)).ofLp l • e l‖ := congrArg norm hvec_exp
      _ ≤ ∑ l : Fin n, ‖(M.quadF (y, w)).ofLp l • e l‖ := norm_sum_le _ _
      _ = ∑ l : Fin n, |(M.quadF (y, w)).ofLp l| := by simp [e, norm_smul]
      _ ≤ ∑ l : Fin n, (∑ i, ∑ j, CΓ l i j) * ‖w‖ ^ 2 := Finset.sum_le_sum fun l _ => hcoord l
      _ = K * ‖w‖ ^ 2 := by simp only [K, Finset.sum_mul]
  have hfd0 : HasFDerivAt M.quadF (0 : (Euc n × Euc n) →L[ℝ] Euc n) (p, 0) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min ρ (c / (K + 1))
    have hδ : 0 < δ := lt_min hρ (div_pos hc (by linarith))
    filter_upwards [ball_mem_nhds (p, (0 : Euc n)) hδ] with x hx
    have hx1 : x.1 ∈ closedBall p ρ := by
      have h1 : dist x.1 p ≤ dist x (p, (0 : Euc n)) := by
        simpa [dist_eq_norm] using norm_fst_le (x - (p, (0 : Euc n)))
      exact h1.trans (hx.le.trans (min_le_left _ _))
    have hx2 : ‖x.2‖ ≤ ‖x - (p, (0 : Euc n))‖ := by
      simpa using norm_snd_le (x - (p, (0 : Euc n)))
    have hx_norm : ‖x - (p, (0 : Euc n))‖ ≤ c / (K + 1) := by
      simpa [dist_eq_norm] using hx.le.trans (min_le_right _ _)
    have hq0 : M.quadF (p, 0) = 0 := by ext l; simp [quadF, ΓVec]
    rw [hq0, sub_zero, zero_apply, sub_zero]
    calc ‖M.quadF x‖
        ≤ K * ‖x.2‖ ^ 2 := hquad_le x.1 hx1 x.2
      _ ≤ K * ‖x - (p, (0 : Euc n))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx2 2) hK_nn
      _ = (K * ‖x - (p, (0 : Euc n))‖) * ‖x - (p, (0 : Euc n))‖ := by ring
      _ ≤ c * ‖x - (p, (0 : Euc n))‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc K * ‖x - (p, (0 : Euc n))‖
              ≤ K * (c / (K + 1)) := mul_le_mul_of_nonneg_left hx_norm hK_nn
            _ ≤ (K + 1) * (c / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
            _ = c := mul_div_cancel₀ c (by linarith)
  exact hfd0.fderiv
def U_V : Set (PathPair n) := {z | ∀ t : I01, (z t).1 ∈ ball M.a₀ M.r₁}
lemma isOpen_U_V : IsOpen M.U_V := by
  rw [Metric.isOpen_iff]
  intro z hz
  have hcomp : IsCompact (Set.univ : Set I01) := isCompact_univ
  have hcont : ContinuousOn (fun t : I01 => M.r₁ - dist (z t).1 M.a₀) univ :=
    (continuous_const.sub ((continuous_fst.comp z.continuous).dist continuous_const)).continuousOn
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial⟩ hcont
  have hpos : 0 < M.r₁ - dist (z t₀).1 M.a₀ := sub_pos.mpr (hz t₀)
  refine ⟨M.r₁ - dist (z t₀).1 M.a₀, hpos, fun w hw t => ?_⟩
  have h1 : dist (w t).1 (z t).1 < M.r₁ - dist (z t₀).1 M.a₀ :=
    calc dist (w t).1 (z t).1 ≤ dist (w t) (z t) := by
            simpa [dist_eq_norm] using norm_fst_le (w t - z t)
      _ ≤ dist w z := BoundedContinuousFunction.dist_coe_le_dist t
      _ < M.r₁ - dist (z t₀).1 M.a₀ := hw
  have h2 : M.r₁ - dist (z t₀).1 M.a₀ ≤ M.r₁ - dist (z t).1 M.a₀ := ht₀ trivial
  have htri : dist (w t).1 M.a₀ ≤ dist (w t).1 (z t).1 + dist (z t).1 M.a₀ := dist_triangle _ _ _
  show dist (w t).1 M.a₀ < M.r₁
  linarith
def quadOp (z : PathPair n) : PathOne n :=
  if h : Continuous (fun t : I01 => M.quadF (z t)) then mkOfCompact ⟨_, h⟩ else 0
lemma quadOp_apply {z : PathPair n} (hz : z ∈ M.U_V) (t : I01) :
    M.quadOp z t = M.quadF (z t) := by
  have hc : Continuous (fun s : I01 => M.quadF (z s)) :=
    M.quadF_contDiffOn.continuousOn.comp_continuous z.continuous fun s => ⟨hz s, trivial⟩
  simp [quadOp, hc]
def dquadOp (z : PathPair n) : PathPair n →L[ℝ] PathOne n :=
  if h : Continuous (fun t : I01 => M.dquadF (z t)) then
    let C : ℝ := ‖mkOfCompact (⟨fun t : I01 => M.dquadF (z t), h⟩ : C(I01, (Euc n × Euc n) →L[ℝ] Euc n))‖
    LinearMap.mkContinuous
      { toFun := fun u =>
          mkOfCompact ⟨fun t => M.dquadF (z t) (u t), h.clm_apply u.continuous⟩
        map_add' := fun u₁ u₂ => BoundedContinuousFunction.ext fun t => map_add (M.dquadF (z t)) (u₁ t) (u₂ t)
        map_smul' := fun c u => BoundedContinuousFunction.ext fun t => map_smul (M.dquadF (z t)) c (u t) }
      C (fun u => by
        change ‖mkOfCompact (⟨fun t : I01 => M.dquadF (z t) (u t), _⟩ : C(I01, Euc n))‖ ≤ C * ‖u‖
        have hC0 : 0 ≤ C := norm_nonneg (mkOfCompact (⟨fun s : I01 => M.dquadF (z s), h⟩ : C(I01, _)))
        refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg u))).mpr ?_
        intro t
        have h1 : ‖M.dquadF (z t)‖ ≤ C :=
          BoundedContinuousFunction.norm_coe_le_norm
            (mkOfCompact (⟨fun s : I01 => M.dquadF (z s), h⟩ : C(I01, _))) t
        calc ‖M.dquadF (z t) (u t)‖ ≤ ‖M.dquadF (z t)‖ * ‖u t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖u‖ := mul_le_mul h1 (BoundedContinuousFunction.norm_coe_le_norm u t) (norm_nonneg _) hC0)
  else 0
lemma dquadOp_apply {z : PathPair n} (hz : z ∈ M.U_V) (u : PathPair n) (t : I01) :
    M.dquadOp z u t = M.dquadF (z t) (u t) := by
  have hc : Continuous (fun s : I01 => M.dquadF (z s)) :=
    M.dquadF_continuousOn.comp_continuous z.continuous fun s => ⟨hz s, trivial⟩
  simp [dquadOp, hc]
private lemma exists_compact_box {z : PathPair n} (hz : z ∈ M.U_V) :
    ∃ ρ > 0, ∃ R > 0,
      let K : Set (Euc n × Euc n) := closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
      IsCompact K ∧ K ⊆ ball M.a₀ M.r₁ ×ˢ univ ∧ ∀ t : I01, closedBall (z t) ρ ⊆ K := by
  have hcomp : IsCompact (Set.univ : Set I01) := isCompact_univ
  have hcont1 : ContinuousOn (fun t : I01 => M.r₁ - dist (z t).1 M.a₀) univ :=
    (continuous_const.sub ((continuous_fst.comp z.continuous).dist continuous_const)).continuousOn
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial⟩ hcont1
  set ρ : ℝ := (M.r₁ - dist (z t₀).1 M.a₀) / 3 with hρ_def
  have hρ : 0 < ρ := by
    have hpos : 0 < M.r₁ - dist (z t₀).1 M.a₀ := sub_pos.mpr (hz t₀)
    linarith [hρ_def]
  set R : ℝ := ‖z‖ + 1 with hR_def
  have hR : 0 < R := by linarith [norm_nonneg z, hR_def]
  refine ⟨ρ, hρ, R, hR, (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, _⟩
    refine ⟨?_, trivial⟩
    have hx' : dist x M.a₀ ≤ M.r₁ - ρ := hx
    show dist x M.a₀ < M.r₁
    linarith
  · intro t ⟨x, y⟩ hxy
    have hxy' : dist (x, y) (z t) ≤ ρ := hxy
    have hx1 : dist x (z t).1 ≤ ρ :=
      (by simpa [dist_eq_norm] using norm_fst_le ((x, y) - z t) : dist x (z t).1 ≤ dist (x, y) (z t)).trans hxy'
    have hy1 : dist y (z t).2 ≤ ρ :=
      (by simpa [dist_eq_norm] using norm_snd_le ((x, y) - z t) : dist y (z t).2 ≤ dist (x, y) (z t)).trans hxy'
    refine ⟨?_, ?_⟩
    · show dist x M.a₀ ≤ M.r₁ - ρ
      have hmin : M.r₁ - dist (z t₀).1 M.a₀ ≤ M.r₁ - dist (z t).1 M.a₀ := ht₀ trivial
      have htri := dist_triangle x (z t).1 M.a₀
      linarith
    · show dist y 0 ≤ R + ρ
      have hz2 : dist (z t).2 0 ≤ R := by
        rw [dist_zero_right]
        exact ((norm_snd_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t)).trans (by linarith)
      linarith [dist_triangle y (z t).2 0]
lemma quadOp_hasStrictFDerivAt {z : PathPair n} (hz : z ∈ M.U_V) :
    HasStrictFDerivAt M.quadOp (M.dquadOp z) z := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ρ, hρ, R, _, hKcomp, hKsub, hKball⟩ := M.exists_compact_box hz
  let K : Set (Euc n × Euc n) := closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
  have huc : UniformContinuousOn M.dquadF K :=
    hKcomp.uniformContinuousOn_of_continuous (M.dquadF_continuousOn.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc ε hε
  let δ : ℝ := min ρ δ₁
  have hδ : 0 < δ := lt_min hρ hδ₁
  have hmem : (ball z δ ×ˢ ball z δ) ∈ 𝓝 (z, z) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hδ, mem_ball_self hδ⟩
  filter_upwards [hmem] with ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  have hz₁U : z₁ ∈ M.U_V := fun t => by
    have h1 : z₁ t ∈ closedBall (z t) ρ :=
      mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hz₁.le.trans (min_le_left _ _)))
    exact (hKsub (hKball t h1)).1
  have hz₂U : z₂ ∈ M.U_V := fun t => by
    have h2 : z₂ t ∈ closedBall (z t) ρ :=
      mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hz₂.le.trans (min_le_left _ _)))
    exact (hKsub (hKball t h2)).1
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))]
  intro t
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, M.quadOp_apply hz₁U, M.quadOp_apply hz₂U,
    M.dquadOp_apply hz]
  let g : (Euc n × Euc n) → Euc n := fun x => M.quadF x - M.dquadF (z t) x
  have hopen : IsOpen (ball M.a₀ M.r₁ ×ˢ (univ : Set (Euc n))) := isOpen_ball.prod isOpen_univ
  have hg_deriv : ∀ x ∈ ball (z t) δ, HasFDerivWithinAt g (M.dquadF x - M.dquadF (z t)) (ball (z t) δ) x := by
    intro x hx
    have hxK : x ∈ K := hKball t (mem_closedBall.mpr (hx.le.trans (min_le_left _ _)))
    have hq : HasFDerivAt M.quadF (M.dquadF x) x :=
      ((M.quadF_contDiffOn.contDiffAt (hopen.mem_nhds (hKsub hxK))).differentiableAt (by decide)).hasFDerivAt
    exact (hq.sub (M.dquadF (z t)).hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ x ∈ ball (z t) δ, ‖M.dquadF x - M.dquadF (z t)‖ ≤ ε := by
    intro x hx
    have hxK : x ∈ K := hKball t (mem_closedBall.mpr (hx.le.trans (min_le_left _ _)))
    have hzK : z t ∈ K := hKball t (mem_closedBall_self hρ.le)
    have hd : dist x (z t) < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
    simpa [dist_eq_norm] using (hδ₁_spec x hxK (z t) hzK hd).le
  have hz₁t : z₁ t ∈ ball (z t) δ := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz₁
  have hz₂t : z₂ t ∈ ball (z t) δ := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz₂
  have hmvt := (convex_ball (z t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bound hz₂t hz₁t
  have hge : g (z₁ t) - g (z₂ t) = M.quadF (z₁ t) - M.quadF (z₂ t) - M.dquadF (z t) (z₁ t - z₂ t) := by
    simp only [g, map_sub]; abel
  rw [hge] at hmvt
  calc ‖M.quadF (z₁ t) - M.quadF (z₂ t) - M.dquadF (z t) ((z₁ - z₂) t)‖
      ≤ ε * ‖z₁ t - z₂ t‖ := hmvt
    _ ≤ ε * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (z₁ - z₂) t) hε.le
lemma dquadOp_norm_sub_lt {z : PathPair n} (hz : z ∈ M.U_V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ M.U_V, dist w z < δ → ‖M.dquadOp w - M.dquadOp z‖ < ε := by
  obtain ⟨ρ, hρ, R, _, hKcomp, hKsub, hKball⟩ := M.exists_compact_box hz
  let K : Set (Euc n × Euc n) := closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
  have huc : UniformContinuousOn M.dquadF K :=
    hKcomp.uniformContinuousOn_of_continuous (M.dquadF_continuousOn.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min ρ δ₁, lt_min hρ hδ₁, fun w hw hwd => ?_⟩
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u => ?_) (half_lt_self hε)
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (half_pos hε).le (norm_nonneg u))).mpr ?_
  intro t
  simp only [_root_.sub_apply, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    M.dquadOp_apply hw, M.dquadOp_apply hz]
  have hwt : dist (w t) (z t) < δ₁ := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (lt_of_lt_of_le hwd (min_le_right _ _))
  have hwK : w t ∈ K := hKball t (mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hwd.le.trans (min_le_left _ _))))
  have hzK : z t ∈ K := hKball t (mem_closedBall_self hρ.le)
  have hd : ‖M.dquadF (w t) - M.dquadF (z t)‖ ≤ ε / 2 := by
    simpa [dist_eq_norm] using (hδ₁_spec (w t) hwK (z t) hzK hwt).le
  calc ‖M.dquadF (w t) (u t) - M.dquadF (z t) (u t)‖
      = ‖(M.dquadF (w t) - M.dquadF (z t)) (u t)‖ := rfl
    _ ≤ ‖M.dquadF (w t) - M.dquadF (z t)‖ * ‖u t‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε / 2) * ‖u‖ := mul_le_mul hd (BoundedContinuousFunction.norm_coe_le_norm u t) (norm_nonneg _) (half_pos hε).le
def psi (z : PathPair n) : PathPair n :=
  pairL (proj1L z - intOp (proj2L z), proj2L z + intOp (M.quadOp z))
def dpsi (z : PathPair n) : PathPair n →L[ℝ] PathPair n :=
  pairL.comp ((proj1L - intOp.comp proj2L).prod (proj2L + intOp.comp (M.dquadOp z)))
lemma psi_hasStrictFDerivAt {z : PathPair n} (hz : z ∈ M.U_V) :
    HasStrictFDerivAt M.psi (M.dpsi z) z := by
  have h1 : HasStrictFDerivAt (fun w => proj1L w - intOp (proj2L w)) (proj1L - intOp.comp proj2L) z :=
    (proj1L - intOp.comp proj2L).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun w => proj2L w + intOp (M.quadOp w))
      (proj2L + intOp.comp (M.dquadOp z)) z :=
    proj2L.hasStrictFDerivAt.add (intOp.hasStrictFDerivAt.comp z (M.quadOp_hasStrictFDerivAt hz))
  exact pairL.hasStrictFDerivAt.comp z (h1.prodMk h2)
def z₀ : PathPair n := constPairL (M.a₀, 0)
lemma z₀_mem_U_V : M.z₀ ∈ M.U_V := fun _ => mem_ball_self M.hr₁
lemma dpsi_z₀_eq : M.dpsi M.z₀ = (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n) := by
  have hd0 : M.dquadOp M.z₀ = 0 := by
    ext u s l
    have h1 : M.dquadOp M.z₀ u s = M.dquadF (M.z₀ s) (u s) := M.dquadOp_apply M.z₀_mem_U_V u s
    have h2 : M.z₀ s = (M.a₀, 0) := rfl
    rw [h1, h2, M.dquadF_zero M.a₀ (mem_ball_self M.hr₁)]
    rfl
  apply ContinuousLinearMap.ext
  intro h
  apply BoundedContinuousFunction.ext
  intro t
  apply Prod.ext
  · rfl
  · change (h t).2 + intOp (M.dquadOp M.z₀ h) t = (h t).2
    rw [hd0]; simp
lemma dpsi_norm_sub_le {w z : PathPair n} :
    ‖M.dpsi w - M.dpsi z‖ ≤ ‖M.dquadOp w - M.dquadOp z‖ := by
  have hnonneg : 0 ≤ ‖M.dquadOp w - M.dquadOp z‖ := ContinuousLinearMap.opNorm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun h => ?_
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hnonneg (norm_nonneg h))).mpr fun t => ?_
  have h1 : ((M.dpsi w - M.dpsi z) h t).1 = 0 := by
    change ((h t).1 - intOp (proj2L h) t) - ((h t).1 - intOp (proj2L h) t) = 0
    exact sub_self _
  have h2 : ((M.dpsi w - M.dpsi z) h t).2 = intOp ((M.dquadOp w - M.dquadOp z) h) t := by
    change ((h t).2 + intOp (M.dquadOp w h) t) - ((h t).2 + intOp (M.dquadOp z h) t) = _
    rw [_root_.sub_apply, map_sub]
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    abel
  have hnorm2 : ‖intOp ((M.dquadOp w - M.dquadOp z) h) t‖ ≤ ‖M.dquadOp w - M.dquadOp z‖ * ‖h‖ := by
    calc ‖intOp ((M.dquadOp w - M.dquadOp z) h) t‖
        ≤ ‖intOp ((M.dquadOp w - M.dquadOp z) h)‖ := BoundedContinuousFunction.norm_coe_le_norm _ t
      _ ≤ ‖intOp (n := n)‖ * ‖(M.dquadOp w - M.dquadOp z) h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖M.dquadOp w - M.dquadOp z‖ * ‖h‖) := by
          have hint : ‖intOp (n := n)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
            rw [one_mul]
            refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s => ?_
            have hle : ∀ u ∈ Set.uIoc (0 : ℝ) s.1, ‖f (proj01 u)‖ ≤ ‖f‖ :=
              fun u _ => BoundedContinuousFunction.norm_coe_le_norm f (proj01 u)
            calc ‖intFun f s.1‖ ≤ ‖f‖ * |s.1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hle
              _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2) (norm_nonneg f)
              _ = ‖f‖ := mul_one _
          exact mul_le_mul hint (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ = ‖M.dquadOp w - M.dquadOp z‖ * ‖h‖ := one_mul _
  exact max_le (by rw [h1, norm_zero]; positivity) (by rw [h2]; exact hnorm2)
lemma psi_z₀ : M.psi M.z₀ = M.z₀ := by
  apply BoundedContinuousFunction.ext
  intro t
  have hq : M.quadOp M.z₀ = 0 := by
    apply BoundedContinuousFunction.ext
    intro s
    rw [M.quadOp_apply M.z₀_mem_U_V]
    ext l
    simp [quadF, ΓVec, z₀, constPairL]
  apply Prod.ext
  · change M.a₀ - intFun (proj2L M.z₀) t.1 = M.a₀
    have h0 : intFun (proj2L M.z₀) t.1 = 0 := by
      simp [intFun, proj2L, z₀, constPairL]
    rw [h0, sub_zero]
  · change (0 : Euc n) + intOp (M.quadOp M.z₀) t = 0
    rw [hq]; simp
lemma psi_hasStrictFDerivAt_z₀ :
    HasStrictFDerivAt M.psi (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n) M.z₀ := by
  rw [← M.dpsi_z₀_eq]; exact M.psi_hasStrictFDerivAt M.z₀_mem_U_V
def psiHomeo : OpenPartialHomeomorph (PathPair n) (PathPair n) :=
  M.psi_hasStrictFDerivAt_z₀.toOpenPartialHomeomorph M.psi
def geod (p v : Euc n) : PathPair n :=
  M.psiHomeo.symm (constPairL (p, v))
def exp (p v : Euc n) : Euc n :=
  (M.geod p v ⟨1, right_mem_Icc.mpr zero_le_one⟩).1
def scalePath (z : PathPair n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : PathPair n :=
  mkOfCompact ⟨fun t =>
    ((z ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩).1,
     s • (z ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩).2),
    by
      have hs_map : Continuous (fun t : I01 =>
          (⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩ : I01)) :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      exact (continuous_fst.comp (z.continuous.comp hs_map)).prodMk
        ((continuous_snd.comp (z.continuous.comp hs_map)).const_smul s)⟩
def revPath (z : PathPair n) : PathPair n :=
  mkOfCompact ⟨fun t =>
    ((z ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩).1,
     -(z ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩).2),
    by
      have hr_map : Continuous (fun t : I01 =>
          (⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩ : I01)) :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      exact (continuous_fst.comp (z.continuous.comp hr_map)).prodMk
        ((continuous_snd.comp (z.continuous.comp hr_map)).neg)⟩
lemma exists_geod_radius :
    ∃ r_g > 0,
      ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
        constPairL (p, v) ∈ M.psiHomeo.target ∧
        M.geod p v ∈ M.U_V ∧
        (∃ L : PathPair n ≃L[ℝ] PathPair n,
          (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
          HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
        revPath (M.geod p v) ∈ M.psiHomeo.source := by
  have hz₀_src : M.z₀ ∈ M.psiHomeo.source := M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
  have hz₀_tgt : M.z₀ ∈ M.psiHomeo.target := by
    rw [← M.psi_z₀]; exact M.psi_hasStrictFDerivAt_z₀.image_mem_toOpenPartialHomeomorph_target
  let L0inv : PathPair n →L[ℝ] PathPair n := dpsi0Equiv (n := n).symm
  have hL0inv_pos : 0 < ‖L0inv‖ + 1 := by linarith [ContinuousLinearMap.opNorm_nonneg L0inv]
  let ε_u : ℝ := (‖L0inv‖ + 1)⁻¹
  have hε_u : 0 < ε_u := inv_pos.mpr hL0inv_pos
  obtain ⟨δ_u, hδ_u, hδ_u_spec⟩ := M.dquadOp_norm_sub_lt M.z₀_mem_U_V hε_u
  obtain ⟨δ_src, hδ_src, hδ_src_sub⟩ := Metric.isOpen_iff.mp (M.psiHomeo.open_source.inter M.isOpen_U_V) M.z₀ ⟨hz₀_src, M.z₀_mem_U_V⟩
  let δ : ℝ := min δ_src δ_u
  have hδ : 0 < δ := lt_min hδ_src hδ_u
  have hδ_good : ∀ z ∈ ball M.z₀ δ, z ∈ M.psiHomeo.source ∧ z ∈ M.U_V ∧ IsUnit (M.dpsi z) := by
    intro z hz
    have h1 := hδ_src_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
    have h2 : dist z M.z₀ < δ_u := lt_of_lt_of_le hz (min_le_right _ _)
    have hnorm : ‖M.dpsi z - M.dpsi M.z₀‖ < ε_u := M.dpsi_norm_sub_le.trans_lt (hδ_u_spec z h1.2 h2)
    have hunit : IsUnit (M.dpsi z) := by
      have hprod_lt : ‖L0inv * (M.dpsi M.z₀ - M.dpsi z)‖ < 1 := by
        have hrev : ‖M.dpsi M.z₀ - M.dpsi z‖ = ‖M.dpsi z - M.dpsi M.z₀‖ := by
          rw [show M.dpsi M.z₀ - M.dpsi z = -(M.dpsi z - M.dpsi M.z₀) by abel,
            ContinuousLinearMap.opNorm_neg]
        calc ‖L0inv * (M.dpsi M.z₀ - M.dpsi z)‖
            ≤ ‖L0inv‖ * ‖M.dpsi M.z₀ - M.dpsi z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖L0inv‖ * ‖M.dpsi z - M.dpsi M.z₀‖ := by rw [hrev]
          _ ≤ ‖L0inv‖ * ε_u := mul_le_mul_of_nonneg_left hnorm.le (ContinuousLinearMap.opNorm_nonneg _)
          _ < (‖L0inv‖ + 1) * ε_u := mul_lt_mul_of_pos_right (lt_add_one ‖L0inv‖) hε_u
          _ = 1 := mul_inv_cancel₀ hL0inv_pos.ne'
      have hu1 : IsUnit (1 - L0inv * (M.dpsi M.z₀ - M.dpsi z)) :=
        (Units.oneSub (L0inv * (M.dpsi M.z₀ - M.dpsi z)) hprod_lt).isUnit
      have hL0inv_mul : L0inv * M.dpsi M.z₀ = 1 := by
        rw [M.dpsi_z₀_eq]; exact ContinuousLinearMap.ext fun h => dpsi0Equiv.symm_apply_apply h
      have heq1 : 1 - L0inv * (M.dpsi M.z₀ - M.dpsi z) = L0inv * M.dpsi z := by
        refine ContinuousLinearMap.ext fun h => ?_
        have h1' : (L0inv * M.dpsi M.z₀) h = h := congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) hL0inv_mul
        change h - L0inv (M.dpsi M.z₀ h - M.dpsi z h) = L0inv (M.dpsi z h)
        rw [map_sub]
        have h2' : L0inv (M.dpsi M.z₀ h) = h := h1'
        rw [h2']; abel
      rw [heq1] at hu1
      have hL0u : IsUnit (M.dpsi M.z₀) := by
        rw [M.dpsi_z₀_eq]
        exact ⟨⟨(dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n), L0inv,
          ContinuousLinearMap.ext fun h => dpsi0Equiv.apply_symm_apply h,
          ContinuousLinearMap.ext fun h => dpsi0Equiv.symm_apply_apply h⟩, rfl⟩
      have heq2 : M.dpsi M.z₀ * (L0inv * M.dpsi z) = M.dpsi z := by
        rw [← mul_assoc, show M.dpsi M.z₀ * L0inv = 1 by
          rw [M.dpsi_z₀_eq]; exact ContinuousLinearMap.ext fun h => dpsi0Equiv.apply_symm_apply h, one_mul]
      rw [← heq2]
      exact hL0u.mul hu1
    exact ⟨h1.1, h1.2, hunit⟩
  have hcont_symm : ContinuousAt M.psiHomeo.symm M.z₀ := M.psiHomeo.continuousAt_symm hz₀_tgt
  have hsymm_z₀ : M.psiHomeo.symm M.z₀ = M.z₀ := by
    have h1 := M.psiHomeo.left_inv hz₀_src
    have h2 : M.psiHomeo M.z₀ = M.z₀ := by change M.psi M.z₀ = M.z₀; exact M.psi_z₀
    rwa [h2] at h1
  have hpre : M.psiHomeo.target ∩ M.psiHomeo.symm ⁻¹' (ball M.z₀ (δ / 2)) ∈ 𝓝 M.z₀ :=
    Filter.inter_mem (M.psiHomeo.open_target.mem_nhds hz₀_tgt)
      (hcont_symm.preimage_mem_nhds (by rw [hsymm_z₀]; exact ball_mem_nhds _ (half_pos hδ)))
  have hpre2 : constPairL ⁻¹' (M.psiHomeo.target ∩ M.psiHomeo.symm ⁻¹' (ball M.z₀ (δ / 2))) ∈ 𝓝 (M.a₀, (0 : Euc n)) :=
    constPairL.continuous.continuousAt.preimage_mem_nhds hpre
  obtain ⟨r_g, hr_g, hrg_sub⟩ := Metric.mem_nhds_iff.mp hpre2
  refine ⟨r_g, hr_g, fun p hp v hv => ?_⟩
  have hpv : (p, v) ∈ ball (M.a₀, (0 : Euc n)) r_g := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp hv
  have hmem := hrg_sub hpv
  have htgt : constPairL (p, v) ∈ M.psiHomeo.target := hmem.1
  have hgeod_ball2 : M.geod p v ∈ ball M.z₀ (δ / 2) := hmem.2
  have hgeod_ball : M.geod p v ∈ ball M.z₀ δ := Metric.ball_subset_ball (half_le_self hδ.le) hgeod_ball2
  have hgeod_good := hδ_good (M.geod p v) hgeod_ball
  refine ⟨htgt, hgeod_good.2.1, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hgeod_good.2.2
    let L : PathPair n ≃L[ℝ] PathPair n :=
      { toLinearEquiv :=
          { toFun := u.val
            invFun := u.inv
            map_add' := map_add _
            map_smul' := map_smul _
            left_inv := fun h => congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) u.inv_val
            right_inv := fun h => congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) u.val_inv }
        continuous_toFun := u.val.continuous
        continuous_invFun := u.inv.continuous }
    have hL : (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) :=
      ContinuousLinearMap.ext fun h => congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) hu
    refine ⟨L, hL, ?_⟩
    have hfd : HasStrictFDerivAt M.psi (L : PathPair n →L[ℝ] PathPair n) (M.geod p v) := by
      rw [hL]; exact M.psi_hasStrictFDerivAt hgeod_good.2.1
    exact M.psiHomeo.hasStrictFDerivAt_symm htgt hfd
  · intro s hs
    apply (hδ_good _ _).1
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖M.geod p v - M.z₀‖ < δ / 2 := by simpa [dist_eq_norm] using hgeod_ball2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_) (half_lt_self hδ)
    let st : I01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩
    have hst : ‖M.geod p v st - M.z₀ st‖ ≤ δ / 2 :=
      ((BoundedContinuousFunction.norm_coe_le_norm (M.geod p v - M.z₀) st).trans_lt hnorm).le
    have h1 : ‖(M.geod p v st).1 - M.a₀‖ ≤ δ / 2 := (norm_fst_le (M.geod p v st - M.z₀ st)).trans hst
    have h2 : ‖s • (M.geod p v st).2 - 0‖ ≤ δ / 2 := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖(M.geod p v st).2‖ ≤ 1 * ‖(M.geod p v st).2‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖(M.geod p v st).2 - 0‖ := by simp
        _ ≤ δ / 2 := (norm_snd_le (M.geod p v st - M.z₀ st)).trans hst
    exact max_le h1 h2
  · apply (hδ_good _ _).1
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖M.geod p v - M.z₀‖ < δ / 2 := by simpa [dist_eq_norm] using hgeod_ball2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_) (half_lt_self hδ)
    let rt : I01 := ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
    have hrt : ‖M.geod p v rt - M.z₀ rt‖ ≤ δ / 2 :=
      ((BoundedContinuousFunction.norm_coe_le_norm (M.geod p v - M.z₀) rt).trans_lt hnorm).le
    have h1 : ‖(M.geod p v rt).1 - M.a₀‖ ≤ δ / 2 := (norm_fst_le (M.geod p v rt - M.z₀ rt)).trans hrt
    have h2 : ‖-(M.geod p v rt).2 - 0‖ ≤ δ / 2 := by
      rw [sub_zero, norm_neg]
      simpa [z₀, constPairL] using (norm_snd_le (M.geod p v rt - M.z₀ rt)).trans hrt
    exact max_le h1 h2
def γExt (p v : Euc n) (t : ℝ) : Euc n :=
  p + intFun (proj2L (M.geod p v)) t
def ξExt (p v : Euc n) (t : ℝ) : Euc n :=
  v - intFun (M.quadOp (M.geod p v)) t
lemma geod_eq_ext {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target) (t : I01) :
    (M.geod p v t).1 = M.γExt p v t.1 ∧ (M.geod p v t).2 = M.ξExt p v t.1 := by
  have hpsi : M.psi (M.geod p v) = constPairL (p, v) := M.psiHomeo.right_inv htgt
  have ht := congrArg (fun z : PathPair n => z t) hpsi
  have h1 : (M.geod p v t).1 - intFun (proj2L (M.geod p v)) t.1 = p := congrArg Prod.fst ht
  have h2 : (M.geod p v t).2 + intFun (M.quadOp (M.geod p v)) t.1 = v := congrArg Prod.snd ht
  exact ⟨by simp only [γExt]; exact eq_add_of_sub_eq h1,
    by simp only [ξExt]; exact eq_sub_of_add_eq h2⟩
lemma γExt_zero (p v : Euc n) : M.γExt p v 0 = p := by simp [γExt, intFun]
lemma ξExt_zero (p v : Euc n) : M.ξExt p v 0 = v := by simp [ξExt, intFun]
lemma γExt_one {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target) :
    M.γExt p v 1 = M.exp p v :=
  (M.geod_eq_ext htgt ⟨1, right_mem_Icc.mpr zero_le_one⟩).1.symm
lemma γExt_hasDerivAt {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (M.γExt p v) (M.ξExt p v t) t := by
  have h := (hasDerivAt_const t p).add (intFun_hasDerivAt (proj2L (M.geod p v)) t)
  have hval : (0 : Euc n) + proj2L (M.geod p v) (proj01 t) = M.ξExt p v t := by
    rw [zero_add]
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    rw [hproj]
    exact (M.geod_eq_ext htgt ⟨t, ht⟩).2
  exact hval ▸ h
lemma ξExt_hasDerivAt {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (M.ξExt p v) (-M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t)) t := by
  have h := (hasDerivAt_const t v).sub (intFun_hasDerivAt (M.quadOp (M.geod p v)) t)
  have hval : (0 : Euc n) - M.quadOp (M.geod p v) (proj01 t) =
      -M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t) := by
    rw [zero_sub]
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    rw [hproj, M.quadOp_apply hU ⟨t, ht⟩]
    have he := M.geod_eq_ext htgt ⟨t, ht⟩
    simp only [quadF, he.1, he.2]
  exact hval ▸ h
lemma geod_const_speed {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    M.inner (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t) = M.inner p v v := by
  let f : ℝ → ℝ := fun s => M.inner (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f 0 s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    have hγm : M.γExt p v s ∈ ball M.a₀ M.r₁ := by
      rw [← (M.geod_eq_ext htgt ⟨s, hs01⟩).1]; exact hU ⟨s, hs01⟩
    have h1 := M.hasDerivAt_inner hγm (M.γExt_hasDerivAt htgt hs01)
      (M.ξExt_hasDerivAt htgt hU hs01) (M.ξExt_hasDerivAt htgt hU hs01)
    have h0 : M.inner (M.γExt p v s)
        (-M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s) +
          M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s)) (M.ξExt p v s) +
        M.inner (M.γExt p v s) (M.ξExt p v s)
        (-M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s) +
          M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s)) = 0 := by
      rw [neg_add_cancel, M.inner_zero_left, M.inner_zero_right, add_zero]
    exact h0 ▸ h1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hf0 : f 0 = M.inner p v v := by simp only [f, M.γExt_zero, M.ξExt_zero]
  linarith
lemma geod_homog {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsrc : scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) :
    M.exp p (s • v) = M.γExt p v s := by
  let z_s : PathPair n := scalePath (M.geod p v) s hs
  have hz_U : z_s ∈ M.U_V := fun t =>
    hU ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩
  have hpsi_zs : M.psi z_s = constPairL (p, s • v) := by
    apply BoundedContinuousFunction.ext
    intro t
    have hst : s * t.1 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩
    let st : I01 := ⟨s * t.1, hst⟩
    have hgeod_st := M.geod_eq_ext htgt st
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · apply Prod.ext
      · change (M.geod p v ⟨0 * t.1, _⟩).1 - intFun (proj2L z_s) t.1 = p
        have h0 : intFun (proj2L z_s) t.1 = 0 := by simp [intFun, proj2L, z_s, scalePath]
        have hst0 : (⟨0 * t.1, hst⟩ : I01) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
        rw [h0, sub_zero, hst0, (M.geod_eq_ext htgt _).1, M.γExt_zero]
      · change (0 : ℝ) • (M.geod p v ⟨0 * t.1, _⟩).2 + intFun (M.quadOp z_s) t.1 = (0 : ℝ) • v
        have hq0 : ∀ u : I01, M.quadOp z_s u = 0 := fun u => by
          rw [M.quadOp_apply hz_U u]
          change M.ΓVec (z_s u).1 ((0 : ℝ) • _) ((0 : ℝ) • _) = 0
          rw [M.ΓVec_smul]; simp
        simp [intFun, hq0]
    · apply Prod.ext
      · change (M.geod p v st).1 - intFun (proj2L z_s) t.1 = p
        have hint1 : intFun (proj2L z_s) t.1 = intFun (proj2L (M.geod p v)) (s * t.1) := by
          simp only [intFun]
          have hcongr : ∫ u in (0 : ℝ)..t.1, (proj2L z_s) (proj01 u) =
              ∫ u in (0 : ℝ)..t.1, s • (proj2L (M.geod p v)) (proj01 (s * u)) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hu01 : u ∈ Icc (0 : ℝ) 1 := by
              rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
            have hsu : s * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hu01.1, mul_le_one₀ hs.2 hu01.1 hu01.2⟩
            have hpsu : proj01 (s * u) = ⟨s * (proj01 u).1,
                ⟨mul_nonneg hs.1 (proj01 u).2.1, mul_le_one₀ hs.2 (proj01 u).2.1 (proj01 u).2.2⟩⟩ := by
              apply Subtype.ext
              simp only [proj01, Set.projIcc_of_mem zero_le_one hsu, Set.projIcc_of_mem zero_le_one hu01]
            change s • (M.geod p v _).2 = s • (M.geod p v (proj01 (s * u))).2
            rw [hpsu]
          rw [hcongr, intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_mul_left (fun y => proj2L (M.geod p v) (proj01 y)) hs_pos.ne']
          rw [mul_zero, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        rw [hint1, hgeod_st.1, γExt]; abel
      · change s • (M.geod p v st).2 + intFun (M.quadOp z_s) t.1 = s • v
        have hint2 : intFun (M.quadOp z_s) t.1 = s • intFun (M.quadOp (M.geod p v)) (s * t.1) := by
          simp only [intFun]
          have hcongr : ∫ u in (0 : ℝ)..t.1, M.quadOp z_s (proj01 u) =
              ∫ u in (0 : ℝ)..t.1, (s * s) • M.quadOp (M.geod p v) (proj01 (s * u)) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hu01 : u ∈ Icc (0 : ℝ) 1 := by
              rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
            have hsu : s * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hu01.1, mul_le_one₀ hs.2 hu01.1 hu01.2⟩
            have hpsu : proj01 (s * u) = ⟨s * (proj01 u).1,
                ⟨mul_nonneg hs.1 (proj01 u).2.1, mul_le_one₀ hs.2 (proj01 u).2.1 (proj01 u).2.2⟩⟩ := by
              apply Subtype.ext
              simp only [proj01, Set.projIcc_of_mem zero_le_one hsu, Set.projIcc_of_mem zero_le_one hu01]
            rw [M.quadOp_apply hz_U, M.quadOp_apply hU, hpsu]
            change M.ΓVec _ (s • _) (s • _) = (s * s) • M.ΓVec _ _ _
            exact M.ΓVec_smul _ s _ _
          rw [hcongr, intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_mul_left (fun y => M.quadOp (M.geod p v) (proj01 y)) hs_pos.ne']
          rw [mul_zero, smul_smul, show (s * s) * s⁻¹ = s by field_simp [hs_pos.ne']]
        rw [hint2, hgeod_st.2, ξExt, smul_sub]; abel
  have hleft : M.psiHomeo.symm (M.psiHomeo z_s) = z_s := M.psiHomeo.left_inv hsrc
  have hgeod_eq : M.geod p (s • v) = z_s := by
    change M.psiHomeo.symm (constPairL (p, s • v)) = z_s
    rw [← hpsi_zs]; exact hleft
  have h1 := congrArg (fun z : PathPair n => (z ⟨1, right_mem_Icc.mpr zero_le_one⟩).1) hgeod_eq
  change M.exp p (s • v) = (M.geod p v ⟨s * 1, _⟩).1 at h1
  rw [h1, (M.geod_eq_ext htgt _).1]
  change M.γExt p v (s * 1) = M.γExt p v s
  rw [mul_one]
lemma geod_reverse {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) (hrev_src : revPath (M.geod p v) ∈ M.psiHomeo.source) :
    let q := M.exp p v
    let w := M.ξExt p v 1
    M.geod q (-w) = revPath (M.geod p v) ∧
    M.exp q (-w) = p ∧
    M.ξExt q (-w) 1 = -v := by
  intro q w
  let z_r : PathPair n := revPath (M.geod p v)
  have hzr_U : z_r ∈ M.U_V := fun t =>
    hU ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
  have hpsi_zr : M.psi z_r = constPairL (q, -w) := by
    apply BoundedContinuousFunction.ext
    intro t
    let rt : I01 := ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
    have hgeod_rt := M.geod_eq_ext htgt rt
    have hgeod_1 := M.geod_eq_ext htgt ⟨1, right_mem_Icc.mpr zero_le_one⟩
    have hc1 : Continuous (fun s : ℝ => (proj2L (M.geod p v)) (proj01 s)) :=
      (proj2L (M.geod p v)).continuous.comp continuous_proj01
    have hc2 : Continuous (fun s : ℝ => M.quadOp (M.geod p v) (proj01 s)) :=
      (M.quadOp (M.geod p v)).continuous.comp continuous_proj01
    apply Prod.ext
    · change (M.geod p v rt).1 - intFun (proj2L z_r) t.1 = q
      have hint1 : intFun (proj2L z_r) t.1 =
          -(intFun (proj2L (M.geod p v)) 1 - intFun (proj2L (M.geod p v)) (1 - t.1)) := by
        simp only [intFun]
        have hcongr : ∫ u in (0 : ℝ)..t.1, (proj2L z_r) (proj01 u) =
            ∫ u in (0 : ℝ)..t.1, -((proj2L (M.geod p v)) (proj01 (1 - u))) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu01 : u ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
          have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu01.2, sub_le_self 1 hu01.1⟩
          have hpu : proj01 (1 - u) = ⟨1 - (proj01 u).1,
              ⟨sub_nonneg.mpr (proj01 u).2.2, sub_le_self 1 (proj01 u).2.1⟩⟩ := by
            apply Subtype.ext
            simp only [proj01, Set.projIcc_of_mem zero_le_one h1u, Set.projIcc_of_mem zero_le_one hu01]
          change -(M.geod p v _).2 = -(M.geod p v (proj01 (1 - u))).2
          rw [hpu]
        rw [hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun y => proj2L (M.geod p v) (proj01 y)) (1 : ℝ)]
        rw [sub_zero]
        congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - t.1))
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) (1 - t.1) 1)
        rw [← hadd]; abel
      rw [hint1, hgeod_rt.1, show q = M.γExt p v 1 from (M.γExt_one htgt).symm]
      simp only [γExt]; abel
    · change -(M.geod p v rt).2 + intFun (M.quadOp z_r) t.1 = -w
      have hint2 : intFun (M.quadOp z_r) t.1 =
          intFun (M.quadOp (M.geod p v)) 1 - intFun (M.quadOp (M.geod p v)) (1 - t.1) := by
        simp only [intFun]
        have hcongr : ∫ u in (0 : ℝ)..t.1, M.quadOp z_r (proj01 u) =
            ∫ u in (0 : ℝ)..t.1, M.quadOp (M.geod p v) (proj01 (1 - u)) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu01 : u ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
          have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu01.2, sub_le_self 1 hu01.1⟩
          have hpu : proj01 (1 - u) = ⟨1 - (proj01 u).1,
              ⟨sub_nonneg.mpr (proj01 u).2.2, sub_le_self 1 (proj01 u).2.1⟩⟩ := by
            apply Subtype.ext
            simp only [proj01, Set.projIcc_of_mem zero_le_one h1u, Set.projIcc_of_mem zero_le_one hu01]
          rw [M.quadOp_apply hzr_U, M.quadOp_apply hU, hpu]
          change M.ΓVec _ (-(M.geod p v _).2) (-(M.geod p v _).2) = M.ΓVec _ _ _
          exact M.ΓVec_neg _ _ _
        rw [hcongr,
          intervalIntegral.integral_comp_sub_left (fun y => M.quadOp (M.geod p v) (proj01 y)) (1 : ℝ)]
        rw [sub_zero]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - t.1))
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) (1 - t.1) 1)
        rw [← hadd]; abel
      rw [hint2, hgeod_rt.2]
      simp only [w, ξExt]; abel
  have hgeod_eq : M.geod q (-w) = z_r := by
    change M.psiHomeo.symm (constPairL (q, -w)) = z_r
    rw [← hpsi_zr]
    exact M.psiHomeo.left_inv hrev_src
  have htgt_q : constPairL (q, -w) ∈ M.psiHomeo.target := by
    rw [← hpsi_zr]; exact M.psiHomeo.map_source hrev_src
  have hexp_q : M.exp q (-w) = p := by
    have h1 := congrArg (fun z : PathPair n => (z ⟨1, right_mem_Icc.mpr zero_le_one⟩).1) hgeod_eq
    have h0 : (⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩ : I01) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
    change M.exp q (-w) = (M.geod p v ⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩).1 at h1
    rw [h1, h0, (M.geod_eq_ext htgt _).1, M.γExt_zero]
  have hξ_q : M.ξExt q (-w) 1 = -v := by
    have h1 := congrArg (fun z : PathPair n => (z ⟨1, right_mem_Icc.mpr zero_le_one⟩).2) hgeod_eq
    rw [(M.geod_eq_ext htgt_q ⟨1, right_mem_Icc.mpr zero_le_one⟩).2] at h1
    have h0 : (⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩ : I01) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
    change M.ξExt q (-w) 1 = -(M.geod p v ⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩).2 at h1
    rw [h1, h0, (M.geod_eq_ext htgt _).2, M.ξExt_zero]
  exact ⟨hgeod_eq, hexp_q, hξ_q⟩
lemma gauss_lemma {r_g : ℝ}
    (hrg : ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
      constPairL (p, v) ∈ M.psiHomeo.target ∧
      M.geod p v ∈ M.U_V ∧
      (∃ L : PathPair n ≃L[ℝ] PathPair n,
        (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
        HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
      revPath (M.geod p v) ∈ M.psiHomeo.source)
    {p v : Euc n} (hp : p ∈ ball M.a₀ r_g) (hv : v ∈ ball (0 : Euc n) r_g) (w : Euc n) :
    HasStrictFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) v ∧
    fderiv ℝ (M.exp p) v v = M.ξExt p v 1 ∧
    M.inner (M.exp p v) (fderiv ℝ (M.exp p) v v) (fderiv ℝ (M.exp p) v w) = M.inner p v w := by
  obtain ⟨htgt, hU, ⟨L, _, hL⟩, hhom, _⟩ := hrg p hp v hv
  let inR : Euc n →L[ℝ] PathPair n := constPairL.comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))
  have hgeod_fd : HasStrictFDerivAt (fun u => M.geod p u) ((L.symm : PathPair n →L[ℝ] PathPair n).comp inR) v := by
    have haff : HasStrictFDerivAt (fun u : Euc n => constPairL (p, u)) inR v := by
      have heq : (fun u : Euc n => constPairL (p, u)) = fun u => constPairL (p, 0) + inR u := by
        funext u; apply BoundedContinuousFunction.ext; intro t; simp [inR, constPairL]
      rw [heq]
      have hsum := (hasStrictFDerivAt_const (constPairL (p, 0)) v).add inR.hasStrictFDerivAt
      rwa [zero_add] at hsum
    exact hL.comp v haff
  let Dgeod : Euc n →L[ℝ] PathPair n := (L.symm : PathPair n →L[ℝ] PathPair n).comp inR
  let eval1Fst : PathPair n →L[ℝ] Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL ⟨1, right_mem_Icc.mpr zero_le_one⟩)
  have hexp_fd : HasStrictFDerivAt (M.exp p) (eval1Fst.comp Dgeod) v :=
    eval1Fst.hasStrictFDerivAt.comp v hgeod_fd
  have hDexp_eq : fderiv ℝ (M.exp p) v = eval1Fst.comp Dgeod := hexp_fd.hasFDerivAt.fderiv
  have hexp_sfd : HasStrictFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) v := hDexp_eq ▸ hexp_fd
  have hrad : fderiv ℝ (M.exp p) v v = M.ξExt p v 1 := by
    have h1 : HasDerivWithinAt (fun s : ℝ => M.exp p (s • v)) (fderiv ℝ (M.exp p) v v) (Icc 0 1) 1 := by
      have hsmul : HasDerivAt (fun s : ℝ => s • v) v 1 := by
        have h := (hasDerivAt_id (1 : ℝ)).smul_const v; rwa [one_smul] at h
      have hf1 : HasFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) ((1 : ℝ) • v) := by
        rw [one_smul]; exact hexp_sfd.hasFDerivAt
      exact (hf1.comp_hasDerivAt 1 hsmul).hasDerivWithinAt
    have h2 : HasDerivWithinAt (M.γExt p v) (M.ξExt p v 1) (Icc 0 1) 1 :=
      (M.γExt_hasDerivAt htgt (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
    have h2' : HasDerivWithinAt (fun s : ℝ => M.exp p (s • v)) (M.ξExt p v 1) (Icc 0 1) 1 :=
      h2.congr (fun s hs => M.geod_homog htgt hU hs (hhom s hs))
        (M.geod_homog htgt hU (right_mem_Icc.mpr zero_le_one) (hhom 1 (right_mem_Icc.mpr zero_le_one)))
    exact (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _ h1 h2'
  refine ⟨hexp_sfd, hrad, ?_⟩
  rw [hrad]
  let Jpair : PathPair n := Dgeod w
  let Jext (t : ℝ) : Euc n := intFun (proj2L Jpair) t
  let J'ext (t : ℝ) : Euc n := (Jpair (proj01 t)).2
  have hJ_int : ∀ t : I01, (Jpair t).1 = Jext t.1 := by
    intro t
    have hEv : (fun u => proj1L (M.geod p u) - intOp (proj2L (M.geod p u))) =ᶠ[𝓝 v]
        (fun _ => BoundedContinuousFunction.const I01 p) := by
      filter_upwards [isOpen_ball.mem_nhds hv] with u hu
      have hu_tgt := (hrg p hp u hu).1
      apply BoundedContinuousFunction.ext
      intro s
      have he := (M.geod_eq_ext hu_tgt s).1
      change (M.geod p u s).1 - intFun (proj2L (M.geod p u)) s.1 = p
      rw [he, γExt]; abel
    have hd1 : HasFDerivAt (fun u => proj1L (M.geod p u) - intOp (proj2L (M.geod p u)))
        ((proj1L - intOp.comp proj2L).comp Dgeod) v :=
      (proj1L - intOp.comp proj2L).hasFDerivAt.comp v hgeod_fd.hasFDerivAt
    have hd2 : HasFDerivAt (fun u => proj1L (M.geod p u) - intOp (proj2L (M.geod p u)))
        (0 : Euc n →L[ℝ] PathOne n) v :=
      (hasFDerivAt_const _ v).congr_of_eventuallyEq hEv
    have h0 := congrArg (fun L : Euc n →L[ℝ] PathOne n => L w t) (hd1.unique hd2)
    change (Jpair t).1 - intFun (proj2L Jpair) t.1 = 0 at h0
    exact sub_eq_zero.mp h0
  have hJext_hasDerivAt : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Jext (J'ext t) t := fun t _ =>
    intFun_hasDerivAt (proj2L Jpair) t
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1,
      M.inner (M.γExt p v t) (M.ξExt p v t) (J'ext t + M.ΓVec (M.γExt p v t) (M.ξExt p v t) (Jext t)) =
        M.inner p v w := by
    intro t ht
    let tI : I01 := ⟨t, ht⟩
    have hline : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      rwa [one_smul, zero_add] at h
    have hcurve : HasDerivAt (fun s : ℝ => M.geod p (v + s • w)) Jpair 0 := by
      have hgv : HasFDerivAt (fun u => M.geod p u) Dgeod (v + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]; exact hgeod_fd.hasFDerivAt
      exact hgv.comp_hasDerivAt 0 hline
    let γs : ℝ → Euc n := fun s => (M.geod p (v + s • w) tI).1
    let ξs : ℝ → Euc n := fun s => (M.geod p (v + s • w) tI).2
    have hγs : HasDerivAt γs (Jext t) 0 := by
      have h := ((ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL tI)).hasFDerivAt.comp_hasDerivAt 0 hcurve
      exact (hJ_int tI) ▸ h
    have hξs : HasDerivAt ξs (J'ext t) 0 := by
      have h := ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp (evalAtL tI)).hasFDerivAt.comp_hasDerivAt 0 hcurve
      have hpt : proj01 t = tI := Set.projIcc_of_mem zero_le_one ht
      have hjeq : (Jpair tI).2 = J'ext t := by simp only [J'ext, hpt]
      exact hjeq ▸ h
    have hγ0 : γs 0 ∈ ball M.a₀ M.r₁ := by
      change (M.geod p (v + (0 : ℝ) • w) tI).1 ∈ ball M.a₀ M.r₁
      rw [zero_smul, add_zero]; exact hU tI
    have hd_lhs := M.hasDerivAt_inner (γ := γs) (u := ξs) (v := ξs) hγ0 hγs hξs hξs
    have hev : (fun s : ℝ => M.inner (γs s) (ξs s) (ξs s)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => M.inner p (v + s • w) (v + s • w)) := by
      have h0mem : (fun s : ℝ => v + s • w) ⁻¹' ball (0 : Euc n) r_g ∈ 𝓝 (0 : ℝ) :=
        hline.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact isOpen_ball.mem_nhds hv)
      filter_upwards [h0mem] with s hs_ball
      have hstgt := (hrg p hp (v + s • w) hs_ball).1
      have hsU := (hrg p hp (v + s • w) hs_ball).2.1
      have he := M.geod_eq_ext hstgt tI
      change M.inner (M.geod p (v + s • w) tI).1 (M.geod p (v + s • w) tI).2 (M.geod p (v + s • w) tI).2 = _
      rw [he.1, he.2]
      exact M.geod_const_speed hstgt hsU ht
    have hd_rhs : HasDerivAt (fun s : ℝ => M.inner p (v + s • w) (v + s • w)) (2 * M.inner p v w) 0 := by
      have hpm : p ∈ ball M.a₀ M.r₁ := by
        have h0 := hU ⟨0, left_mem_Icc.mpr zero_le_one⟩
        rwa [(M.geod_eq_ext htgt ⟨0, left_mem_Icc.mpr zero_le_one⟩).1, M.γExt_zero] at h0
      have hpoly : (fun s : ℝ => M.inner p (v + s • w) (v + s • w)) =
          fun s => M.inner p v v + s * (2 * M.inner p v w) + s ^ 2 * M.inner p w w := by
        ext s
        rw [M.inner_add_left, M.inner_add_right, M.inner_add_right, M.inner_smul_left,
          M.inner_smul_right, M.inner_smul_left, M.inner_smul_right, M.inner_symm hpm w v]
        ring
      rw [hpoly]
      have h1 := ((hasDerivAt_const (0 : ℝ) (M.inner p v v)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (2 * M.inner p v w))).add
        (((hasDerivAt_pow 2 (0 : ℝ))).mul_const (M.inner p w w))
      exact h1.congr_deriv (by norm_num)
    have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    have he0 := M.geod_eq_ext htgt tI
    simp only [γs, ξs, zero_smul, add_zero, he0.1, he0.2] at heq
    have hγm : M.γExt p v t ∈ ball M.a₀ M.r₁ := by rw [← he0.1]; exact hU tI
    rw [M.inner_symm hγm (J'ext t + M.ΓVec (M.γExt p v t) (Jext t) (M.ξExt p v t)) (M.ξExt p v t),
      M.ΓVec_symm hγm (Jext t) (M.ξExt p v t)] at heq
    linarith
  let hfun : ℝ → ℝ := fun t => M.inner (M.γExt p v t) (M.ξExt p v t) (Jext t) - t * M.inner p v w
  have hfun_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt hfun 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγm : M.γExt p v t ∈ ball M.a₀ M.r₁ := by
      rw [← (M.geod_eq_ext htgt ⟨t, ht⟩).1]; exact hU ⟨t, ht⟩
    have h1 := M.hasDerivAt_inner hγm (M.γExt_hasDerivAt htgt ht)
      (M.ξExt_hasDerivAt htgt hU ht) (hJext_hasDerivAt t ht)
    have h2 := h1.sub ((hasDerivAt_id t).mul_const (M.inner p v w))
    have h0 : M.inner (M.γExt p v t)
        (-M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t) +
          M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t)) (Jext t) +
        M.inner (M.γExt p v t) (M.ξExt p v t)
          (J'ext t + M.ΓVec (M.γExt p v t) (M.ξExt p v t) (Jext t)) -
        1 * M.inner p v w = 0 := by
      rw [neg_add_cancel, M.inner_zero_left, zero_add, one_mul, hkey t ht, sub_self]
    exact h0 ▸ h2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hfun_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hh0 : hfun 0 = 0 := by simp [hfun, Jext, intFun, M.inner_zero_right]
  have hh1 : hfun 1 = M.inner (M.exp p v) (M.ξExt p v 1) (fderiv ℝ (M.exp p) v w) - M.inner p v w := by
    simp only [hfun, one_mul, M.γExt_one htgt]
    congr 2
    rw [← hJ_int ⟨1, right_mem_Icc.mpr zero_le_one⟩, hDexp_eq]
    rfl
  linarith
def EMap (x : Euc n × Euc n) : Euc n × Euc n := (x.1, M.exp x.1 x.2)
def eEquiv : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n) :=
  { toLinearEquiv :=
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        map_add' := fun x y => by ext <;> simp [add_comm, add_left_comm]
        map_smul' := fun c x => by ext <;> simp [smul_add]
        left_inv := fun x => by ext <;> simp
        right_inv := fun x => by ext <;> simp }
    continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
    continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
lemma EMap_hasStrictFDerivAt_zero :
    HasStrictFDerivAt M.EMap (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (M.a₀, 0) := by
  have hz₀_src : M.z₀ ∈ M.psiHomeo.source := M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
  have hz₀_tgt : M.z₀ ∈ M.psiHomeo.target := by
    rw [← M.psi_z₀]; exact M.psi_hasStrictFDerivAt_z₀.image_mem_toOpenPartialHomeomorph_target
  have hsymm_z₀ : M.psiHomeo.symm M.z₀ = M.z₀ := by
    have h1 := M.psiHomeo.left_inv hz₀_src
    have h2 : M.psiHomeo M.z₀ = M.z₀ := M.psi_z₀
    rwa [h2] at h1
  have hpsi_at : HasStrictFDerivAt M.psi (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n) (M.psiHomeo.symm M.z₀) := by
    rw [hsymm_z₀]; exact M.psi_hasStrictFDerivAt_z₀
  have hsymm_fd : HasStrictFDerivAt M.psiHomeo.symm (dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n) M.z₀ :=
    M.psiHomeo.hasStrictFDerivAt_symm hz₀_tgt hpsi_at
  have hgeod_fd : HasStrictFDerivAt (fun x : Euc n × Euc n => M.geod x.1 x.2)
      ((dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n).comp constPairL) (M.a₀, 0) :=
    hsymm_fd.comp (M.a₀, 0) constPairL.hasStrictFDerivAt
  let eval1Fst : PathPair n →L[ℝ] Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL ⟨1, right_mem_Icc.mpr zero_le_one⟩)
  have hexp_fd : HasStrictFDerivAt (fun x : Euc n × Euc n => M.exp x.1 x.2)
      (eval1Fst.comp ((dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n).comp constPairL)) (M.a₀, 0) :=
    eval1Fst.hasStrictFDerivAt.comp (M.a₀, 0) hgeod_fd
  have hE_fd := (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasStrictFDerivAt.prodMk hexp_fd
  have hL_eq : (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
      (eval1Fst.comp ((dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n).comp constPairL)) =
      (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
    change x.1 + intFun (proj2L (constPairL x)) 1 = x.1 + x.2
    have hint : intFun (proj2L (constPairL x)) 1 = x.2 := by
      simp [intFun, proj2L, constPairL]
    rw [hint]
  rw [hL_eq] at hE_fd
  exact hE_fd
def EHomeo : OpenPartialHomeomorph (Euc n × Euc n) (Euc n × Euc n) :=
  M.EMap_hasStrictFDerivAt_zero.toOpenPartialHomeomorph M.EMap
def log (p q : Euc n) : Euc n := (M.EHomeo.symm (p, q)).2
lemma EMap_zero : M.EMap (M.a₀, 0) = (M.a₀, M.a₀) := by
  have hz₀_src : M.z₀ ∈ M.psiHomeo.source := M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
  have hgeod0 : M.geod M.a₀ 0 = M.z₀ := by
    change M.psiHomeo.symm M.z₀ = M.z₀
    have h1 := M.psiHomeo.left_inv hz₀_src
    have h2 : M.psiHomeo M.z₀ = M.z₀ := M.psi_z₀
    rwa [h2] at h1
  refine Prod.ext rfl ?_
  change (M.geod M.a₀ 0 ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 = M.a₀
  rw [hgeod0]; rfl
lemma EHomeo_symm_hasStrictFDerivAt_diag :
    HasStrictFDerivAt M.EHomeo.symm (eEquiv (n := n).symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (M.a₀, M.a₀) := by
  have htgt : (M.a₀, M.a₀) ∈ M.EHomeo.target := by
    rw [← M.EMap_zero]; exact M.EMap_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target
  have hsymm0 : M.EHomeo.symm (M.a₀, M.a₀) = (M.a₀, 0) := by
    have hsrc : (M.a₀, (0 : Euc n)) ∈ M.EHomeo.source :=
      M.EMap_hasStrictFDerivAt_zero.mem_toOpenPartialHomeomorph_source
    have h1 := M.EHomeo.left_inv hsrc
    have h2 : M.EHomeo (M.a₀, 0) = (M.a₀, M.a₀) := M.EMap_zero
    rwa [h2] at h1
  have hfd : HasStrictFDerivAt M.EMap (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
      (M.EHomeo.symm (M.a₀, M.a₀)) := by
    rw [hsymm0]; exact M.EMap_hasStrictFDerivAt_zero
  exact M.EHomeo.hasStrictFDerivAt_symm htgt hfd
lemma log_hasStrictFDerivAt_diag :
    HasStrictFDerivAt (fun x : Euc n × Euc n => M.log x.1 x.2)
      (ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n))
      (M.a₀, M.a₀) := by
  have h := (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasStrictFDerivAt.comp (M.a₀, M.a₀)
    M.EHomeo_symm_hasStrictFDerivAt_diag
  have hL : (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp (eEquiv (n := n).symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) =
      ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n) :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [hL] at h
  exact h
set_option maxHeartbeats 800000 in
lemma exists_normal_package (hn : 0 < n) :
    ∃ (r_g r_m r_e r_n ρ_0 m_g M_g L_g : ℝ),
      0 < r_g ∧ 0 < r_m ∧ 0 < r_e ∧ 0 < r_n ∧ 0 < ρ_0 ∧ 0 < m_g ∧ 0 < M_g ∧ 0 ≤ L_g ∧
      r_m < M.r₁ ∧ r_n ≤ r_e ∧ r_e ≤ r_m ∧ r_m ≤ r_g ∧
      (∀ y ∈ closedBall M.a₀ r_m, ∀ v : Euc n,
        m_g * ‖v‖ ≤ M.gnorm y v ∧ M.gnorm y v ≤ M_g * ‖v‖) ∧
      (∀ y₁ ∈ closedBall M.a₀ r_m, ∀ y₂ ∈ closedBall M.a₀ r_m, ∀ u v : Euc n,
        |M.inner y₁ u v - M.inner y₂ u v| ≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖) ∧
      (∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
        constPairL (p, v) ∈ M.psiHomeo.target ∧
        M.geod p v ∈ M.U_V ∧
        (∃ L : PathPair n ≃L[ℝ] PathPair n,
          (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
          HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
        revPath (M.geod p v) ∈ M.psiHomeo.source) ∧
      (∀ p ∈ ball M.a₀ r_e, ∀ v ∈ ball (0 : Euc n) r_e,
        (p, v) ∈ M.EHomeo.source ∧
        ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EMap (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, v)) ∧
      (∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
        v ∈ ball (0 : Euc n) r_e ∧
        M.exp p v ∈ ball M.a₀ r_m ∧
        (p, M.exp p v) ∈ M.EHomeo.target ∧
        M.log p (M.exp p v) = v ∧
        (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m) ∧
      (∀ p ∈ ball M.a₀ r_n, ∀ q ∈ ball M.a₀ r_n,
        (p, q) ∈ M.EHomeo.target ∧
        M.log p q ∈ ball (0 : Euc n) r_e ∧
        M.gnorm p (M.log p q) < ρ_0 / 2 ∧
        M.exp p (M.log p q) = q ∧
        M.ξExt q (M.log q p) 1 = -M.log p q ∧
        ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, q)) := by
  obtain ⟨r_g, hr_g, hrg⟩ := M.exists_geod_radius
  let r_m : ℝ := min (M.r₁ / 2) r_g
  have hr_m : 0 < r_m := lt_min (half_pos M.hr₁) hr_g
  have hrm_lt : r_m < M.r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self M.hr₁)
  have hrm_rg : r_m ≤ r_g := min_le_right _ _
  obtain ⟨m_g, hm_g, M_g, hM_g, L_g, hL_g, hmbd, hmlip⟩ :=
    M.exists_metric_bounds hn hr_m hrm_lt
  have hE0_src : (M.a₀, (0 : Euc n)) ∈ M.EHomeo.source :=
    M.EMap_hasStrictFDerivAt_zero.mem_toOpenPartialHomeomorph_source
  obtain ⟨r_esrc, hr_esrc, hresrc_sub⟩ := Metric.isOpen_iff.mp M.EHomeo.open_source (M.a₀, 0) hE0_src
  let E0inv : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) := eEquiv (n := n).symm
  let L0inv : PathPair n →L[ℝ] PathPair n := dpsi0Equiv (n := n).symm
  have hL0inv_nn : 0 ≤ ‖L0inv‖ := ContinuousLinearMap.opNorm_nonneg _
  have hE0inv_nn : 0 ≤ ‖E0inv‖ := ContinuousLinearMap.opNorm_nonneg _
  let ε_d : ℝ := min ((2 * (‖L0inv‖ + 1))⁻¹) ((4 * (‖L0inv‖ + 1) ^ 2 * (‖E0inv‖ + 1))⁻¹)
  have hε_d : 0 < ε_d := lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity))
  obtain ⟨δ_d, hδ_d, hδ_d_spec⟩ := M.dquadOp_norm_sub_lt M.z₀_mem_U_V hε_d
  have hgeod_cont : ContinuousAt (fun x : Euc n × Euc n => M.geod x.1 x.2) (M.a₀, 0) := by
    have hz₀_tgt : constPairL (M.a₀, (0 : Euc n)) ∈ M.psiHomeo.target := by
      change M.z₀ ∈ M.psiHomeo.target
      rw [← M.psi_z₀]; exact M.psi_hasStrictFDerivAt_z₀.image_mem_toOpenPartialHomeomorph_target
    exact ContinuousAt.comp (g := M.psiHomeo.symm) (f := constPairL)
      (M.psiHomeo.continuousAt_symm hz₀_tgt) constPairL.continuous.continuousAt
  have hgeod0 : M.geod M.a₀ 0 = M.z₀ := by
    have h1 := M.psiHomeo.left_inv M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
    have h2 : M.psiHomeo M.z₀ = M.z₀ := M.psi_z₀
    change M.psiHomeo.symm M.z₀ = M.z₀; rwa [h2] at h1
  obtain ⟨r_ed, hr_ed, hred_sub⟩ := Metric.continuousAt_iff.mp hgeod_cont δ_d hδ_d
  let r_e : ℝ := min (min r_m r_esrc) r_ed
  have hr_e : 0 < r_e := lt_min (lt_min hr_m hr_esrc) hr_ed
  have hre_rm : r_e ≤ r_m := (min_le_left _ _).trans (min_le_left _ _)
  have hre_rg : r_e ≤ r_g := hre_rm.trans hrm_rg
  have hE_inv : ∀ p ∈ ball M.a₀ r_e, ∀ v ∈ ball (0 : Euc n) r_e,
      (p, v) ∈ M.EHomeo.source ∧
      ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EMap (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, v) := by
    intro p hp v hv
    have hpv_re : (p, v) ∈ ball (M.a₀, (0 : Euc n)) r_e := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp hv
    have hsrc : (p, v) ∈ M.EHomeo.source :=
      hresrc_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hpv_re)
    have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball hre_rg hp
    have hv_rg : v ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball hre_rg hv
    obtain ⟨_, hU, ⟨L, hL_eq, hL_fd⟩, _, _⟩ := hrg p hp_rg v hv_rg
    let eval1Fst : PathPair n →L[ℝ] Euc n :=
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    let DE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) :=
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
        (eval1Fst.comp ((L.symm : PathPair n →L[ℝ] PathPair n).comp constPairL))
    have hDE_fd : HasStrictFDerivAt M.EMap DE (p, v) := by
      have hgeod_fd : HasStrictFDerivAt (fun x : Euc n × Euc n => M.geod x.1 x.2)
          ((L.symm : PathPair n →L[ℝ] PathPair n).comp constPairL) (p, v) :=
        hL_fd.comp (p, v) constPairL.hasStrictFDerivAt
      exact (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasStrictFDerivAt.prodMk
        (eval1Fst.hasStrictFDerivAt.comp (p, v) hgeod_fd)
    have hdist_z : dist (M.geod p v) M.z₀ < δ_d := by
      have hpv_lt : dist (p, v) (M.a₀, (0 : Euc n)) < r_ed := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right (min r_m r_esrc) r_ed))
          (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right (min r_m r_esrc) r_ed))
      have h1 := @hred_sub (p, v) hpv_lt
      dsimp only at h1
      rwa [hgeod0] at h1
    have hdpsi_lt : ‖M.dpsi (M.geod p v) - M.dpsi M.z₀‖ < ε_d :=
      M.dpsi_norm_sub_le.trans_lt (hδ_d_spec (M.geod p v) hU hdist_z)
    have hL_diff : ‖(L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)‖ < ε_d := by
      rwa [hL_eq, ← M.dpsi_z₀_eq]
    have hLinv_norm : ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ ≤ 2 * (‖L0inv‖ + 1) := by
      have hsub_id : (L.symm : PathPair n →L[ℝ] PathPair n) =
          L0inv - (L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv := by
        refine ContinuousLinearMap.ext fun h => ?_
        change L.symm h = dpsi0Equiv.symm h - L.symm (L (dpsi0Equiv.symm h) - dpsi0Equiv (dpsi0Equiv.symm h))
        rw [map_sub, L.symm_apply_apply, dpsi0Equiv.apply_symm_apply]; abel
      have hle1 : ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ ≤
          ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (ε_d * ‖L0inv‖) := by
        calc ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖
            ≤ ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv‖ := by
              conv_lhs => rw [hsub_id]
              exact norm_sub_le L0inv _
          _ ≤ ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * ‖(L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)‖ * ‖L0inv‖ := by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hL0inv_nn)
          _ ≤ ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (ε_d * ‖L0inv‖) := by
              rw [← mul_assoc]
              gcongr
      have heps_half : ε_d * ‖L0inv‖ ≤ 1 / 2 := by
        calc ε_d * ‖L0inv‖ ≤ (2 * (‖L0inv‖ + 1))⁻¹ * (‖L0inv‖ + 1) :=
              mul_le_mul (min_le_left _ _) (by linarith) hL0inv_nn (by positivity)
          _ = 1 / 2 := by field_simp [show (‖L0inv‖ + 1 : ℝ) ≠ 0 by linarith]
      have h2 : ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (ε_d * ‖L0inv‖) ≤
          ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left heps_half (ContinuousLinearMap.opNorm_nonneg _)
      linarith
    have hLinv_diff : ‖(L.symm : PathPair n →L[ℝ] PathPair n) - L0inv‖ ≤
        2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by
      have hid : (L.symm : PathPair n →L[ℝ] PathPair n) - L0inv =
          -((L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv) := by
        refine ContinuousLinearMap.ext fun h => ?_
        change L.symm h - dpsi0Equiv.symm h = -(L.symm (L (dpsi0Equiv.symm h) - dpsi0Equiv (dpsi0Equiv.symm h)))
        rw [map_sub, L.symm_apply_apply, dpsi0Equiv.apply_symm_apply]; abel
      rw [hid, ContinuousLinearMap.opNorm_neg]
      calc ‖(L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv‖
          ≤ ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * ‖(L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)‖ * ‖L0inv‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hL0inv_nn)
        _ ≤ (2 * (‖L0inv‖ + 1)) * ε_d * (‖L0inv‖ + 1) := by
            refine mul_le_mul (mul_le_mul hLinv_norm hL_diff.le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
              (by linarith) hL0inv_nn (by positivity)
        _ = 2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by ring
    have hDE_diff : ‖DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ ≤
        2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h1 : ((DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) x).1 = 0 := sub_self _
      have h2 : ((DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) x).2 =
          ((((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 := by
        change (L.symm (constPairL x) ⟨1, _⟩).1 - (x.1 + x.2) =
          (L.symm (constPairL x) ⟨1, _⟩).1 - (L0inv (constPairL x) ⟨1, _⟩).1
        congr 1
        change x.1 + x.2 = x.1 + intFun (proj2L (constPairL x)) 1
        simp [intFun, proj2L, constPairL]
      have hnorm2 : ‖(((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1‖ ≤
          2 * (‖L0inv‖ + 1) ^ 2 * ε_d * ‖x‖ := by
        calc ‖(((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1‖
            ≤ ‖((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x) ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ :=
              norm_fst_le _
          _ ≤ ‖((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x)‖ :=
              BoundedContinuousFunction.norm_coe_le_norm _ _
          _ ≤ ‖(L.symm : PathPair n →L[ℝ] PathPair n) - L0inv‖ * ‖constPairL x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * (‖L0inv‖ + 1) ^ 2 * ε_d) * ‖x‖ := by
              have hc : ‖constPairL x‖ ≤ ‖x‖ := by
                refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun _ => le_rfl
              exact mul_le_mul hLinv_diff hc (norm_nonneg _) (by positivity)
      exact max_le (by rw [h1, norm_zero]; positivity) (by rw [h2]; exact hnorm2)
    have hprod_lt : ‖E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)‖ < 1 := by
      have hrev : ‖(eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE‖ =
          ‖DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ := by
        rw [show (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE =
          -(DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) by abel,
          ContinuousLinearMap.opNorm_neg]
      calc ‖E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)‖
          ≤ ‖E0inv‖ * ‖(eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖E0inv‖ * ‖DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ := by rw [hrev]
        _ ≤ ‖E0inv‖ * (2 * (‖L0inv‖ + 1) ^ 2 * ε_d) := mul_le_mul_of_nonneg_left hDE_diff hE0inv_nn
        _ < (‖E0inv‖ + 1) * (2 * (‖L0inv‖ + 1) ^ 2 * ε_d) := by
            have : 0 < 2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by positivity
            linarith
        _ ≤ (‖E0inv‖ + 1) * (2 * (‖L0inv‖ + 1) ^ 2 * (4 * (‖L0inv‖ + 1) ^ 2 * (‖E0inv‖ + 1))⁻¹) := by
            gcongr; exact min_le_right _ _
        _ = 1 / 2 := by
            have h1 : (‖L0inv‖ + 1 : ℝ) ≠ 0 := by linarith
            have h2 : (‖E0inv‖ + 1 : ℝ) ≠ 0 := by linarith
            field_simp [h1, h2]; ring
        _ < 1 := by norm_num
    have hu1 : IsUnit (1 - E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)) :=
      (Units.oneSub _ hprod_lt).isUnit
    have heq1 : 1 - E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE) = E0inv * DE := by
      refine ContinuousLinearMap.ext fun x => ?_
      change x - eEquiv.symm (eEquiv x - DE x) = eEquiv.symm (DE x)
      rw [map_sub, eEquiv.symm_apply_apply]; abel
    rw [heq1] at hu1
    have hE0u : IsUnit (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) :=
      ⟨⟨(eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)), E0inv,
        ContinuousLinearMap.ext fun h => eEquiv.apply_symm_apply h,
        ContinuousLinearMap.ext fun h => eEquiv.symm_apply_apply h⟩, rfl⟩
    have hDE_unit : IsUnit DE := by
      have heq2 : (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) * (E0inv * DE) = DE := by
        rw [← mul_assoc, show (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) * E0inv = 1 by
          exact ContinuousLinearMap.ext fun h => eEquiv.apply_symm_apply h, one_mul]
      rw [← heq2]; exact hE0u.mul hu1
    obtain ⟨u, hu⟩ := hDE_unit
    let LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n) :=
      { toLinearEquiv :=
          { toFun := u.val
            invFun := u.inv
            map_add' := map_add _
            map_smul' := map_smul _
            left_inv := fun h => congrArg (fun f : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) u.inv_val
            right_inv := fun h => congrArg (fun f : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) u.val_inv }
        continuous_toFun := u.val.continuous
        continuous_invFun := u.inv.continuous }
    refine ⟨hsrc, LE, ?_⟩
    have hLE : (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) = DE :=
      ContinuousLinearMap.ext fun h => congrArg (fun f : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) hu
    rw [hLE]; exact hDE_fd
  obtain ⟨r_b, hr_b, hrb_sub⟩ := Metric.continuousAt_iff.mp hgeod_cont r_m hr_m
  let r_v : ℝ := min r_e r_b
  have hr_v : 0 < r_v := lt_min hr_e hr_b
  let ρ_0 : ℝ := m_g * r_v
  have hρ_0 : 0 < ρ_0 := mul_pos hm_g hr_v
  have hE0_tgt : (M.a₀, M.a₀) ∈ M.EHomeo.target := by
    rw [← M.EMap_zero]; exact M.EMap_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target
  have hsymm_cont : ContinuousAt M.EHomeo.symm (M.a₀, M.a₀) := M.EHomeo.continuousAt_symm hE0_tgt
  have hsymm0 : M.EHomeo.symm (M.a₀, M.a₀) = (M.a₀, 0) := by
    have h1 := M.EHomeo.left_inv hE0_src
    have h2 : M.EHomeo (M.a₀, 0) = (M.a₀, M.a₀) := M.EMap_zero
    rwa [h2] at h1
  let r_l : ℝ := min r_v (ρ_0 / (2 * M_g))
  have hr_l : 0 < r_l := lt_min hr_v (div_pos hρ_0 (by positivity))
  have hpre_E : M.EHomeo.target ∩ M.EHomeo.symm ⁻¹' (ball (M.a₀, (0 : Euc n)) r_l) ∈ 𝓝 (M.a₀, M.a₀) :=
    Filter.inter_mem (M.EHomeo.open_target.mem_nhds hE0_tgt)
      (hsymm_cont.preimage_mem_nhds (by rw [hsymm0]; exact ball_mem_nhds _ hr_l))
  obtain ⟨r_n0, hr_n0, hrn0_sub⟩ := Metric.mem_nhds_iff.mp hpre_E
  let r_n : ℝ := min r_v r_n0
  have hr_n : 0 < r_n := lt_min hr_v hr_n0
  have hrn_rv : r_n ≤ r_v := min_le_left _ _
  have hrn_re : r_n ≤ r_e := hrn_rv.trans (min_le_left _ _)
  have hrn_rm : r_n ≤ r_m := hrn_re.trans hre_rm
  have hball_exp : ∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
      v ∈ ball (0 : Euc n) r_e ∧
      M.exp p v ∈ ball M.a₀ r_m ∧
      (p, M.exp p v) ∈ M.EHomeo.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m := by
    intro p hp v hgn
    have hp_rm : p ∈ closedBall M.a₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrn_rm hp)
    have hnv_lt : ‖v‖ < r_v := by
      have h1 := (hmbd p hp_rm v).1
      have h2 : m_g * ‖v‖ < m_g * r_v := lt_of_le_of_lt h1 hgn
      exact (mul_lt_mul_iff_right₀ hm_g).mp h2
    have hv_rv : v ∈ ball (0 : Euc n) r_v := by simpa [Metric.mem_ball] using hnv_lt
    have hv_re : v ∈ ball (0 : Euc n) r_e := Metric.ball_subset_ball (min_le_left _ _) hv_rv
    have hp_re : p ∈ ball M.a₀ r_e := Metric.ball_subset_ball hrn_re hp
    obtain ⟨hsrc, LE, hLE⟩ := hE_inv p hp_re v hv_re
    have hpv_rb : (p, v) ∈ ball (M.a₀, (0 : Euc n)) r_b := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.ball_subset_ball (hrn_rv.trans (min_le_right _ _)) hp)
        (Metric.ball_subset_ball (min_le_right _ _) hv_rv)
    have hgeod_rm : dist (M.geod p v) M.z₀ < r_m := by
      have h1 := @hrb_sub (p, v) (Metric.mem_ball.mp hpv_rb)
      dsimp only at h1
      rwa [hgeod0] at h1
    have htgt_geod := (hrg p (Metric.ball_subset_ball hre_rg hp_re) v (Metric.ball_subset_ball hre_rg hv_re)).1
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m := fun t ht => by
      have h1 := (M.geod_eq_ext htgt_geod ⟨t, ht⟩).1
      rw [← h1]
      show dist (M.geod p v ⟨t, ht⟩).1 M.a₀ < r_m
      calc dist (M.geod p v ⟨t, ht⟩).1 M.a₀
          ≤ dist (M.geod p v ⟨t, ht⟩) (M.z₀ ⟨t, ht⟩) := by
            simpa [dist_eq_norm, z₀, constPairL] using norm_fst_le (M.geod p v ⟨t, ht⟩ - M.z₀ ⟨t, ht⟩)
        _ ≤ dist (M.geod p v) M.z₀ := BoundedContinuousFunction.dist_coe_le_dist _
        _ < r_m := hgeod_rm
    have hexp_ball : M.exp p v ∈ ball M.a₀ r_m := by
      rw [← M.γExt_one htgt_geod]; exact hγ_ball 1 (right_mem_Icc.mpr zero_le_one)
    have htgt_E : (p, M.exp p v) ∈ M.EHomeo.target := M.EHomeo.map_source hsrc
    have hleft_E : M.EHomeo.symm (p, M.exp p v) = (p, v) := M.EHomeo.left_inv hsrc
    have hlog_eq : M.log p (M.exp p v) = v := congrArg Prod.snd hleft_E
    have hsymm_fd : HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v) := by
      have hfd' : HasStrictFDerivAt M.EMap (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
          (M.EHomeo.symm (p, M.exp p v)) := by rw [hleft_E]; exact hLE
      exact M.EHomeo.hasStrictFDerivAt_symm htgt_E hfd'
    exact ⟨hv_re, hexp_ball, htgt_E, hlog_eq, ⟨LE, hsymm_fd⟩, hγ_ball⟩
  refine ⟨r_g, r_m, r_e, r_n, ρ_0, m_g, M_g, L_g,
    hr_g, hr_m, hr_e, hr_n, hρ_0, hm_g, hM_g, hL_g,
    hrm_lt, hrn_re, hre_rm, hrm_rg, hmbd, hmlip, hrg, hE_inv, hball_exp, ?_⟩
  intro p hp q hq
  have hpq_rn0 : (p, q) ∈ ball (M.a₀, M.a₀) r_n0 := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.ball_subset_ball (min_le_right _ _) hp) (Metric.ball_subset_ball (min_le_right _ _) hq)
  obtain ⟨htgt_E, hsymm_ball⟩ := hrn0_sub hpq_rn0
  have hsymm_fst : (M.EHomeo.symm (p, q)).1 = p := by
    have h1 := M.EHomeo.right_inv htgt_E
    exact congrArg Prod.fst h1
  have hexp_log : M.exp p (M.log p q) = q := by
    have h1 := M.EHomeo.right_inv htgt_E
    have h2 : M.EHomeo.symm (p, q) = (p, M.log p q) := Prod.ext hsymm_fst rfl
    rw [h2] at h1
    exact congrArg Prod.snd h1
  have hlog_rl : M.log p q ∈ ball (0 : Euc n) r_l := by
    have h1 : dist (M.EHomeo.symm (p, q)).2 (0 : Euc n) < r_l :=
      (by simpa [dist_eq_norm] using norm_snd_le (M.EHomeo.symm (p, q) - (M.a₀, (0 : Euc n))) :
        dist (M.EHomeo.symm (p, q)).2 0 ≤ dist (M.EHomeo.symm (p, q)) (M.a₀, 0)).trans_lt hsymm_ball
    exact h1
  have hlog_re : M.log p q ∈ ball (0 : Euc n) r_e :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hlog_rl
  have hgn_half : M.gnorm p (M.log p q) < ρ_0 / 2 := by
    have hp_rm : p ∈ closedBall M.a₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrn_rm hp)
    have hnorm_lt : ‖M.log p q‖ < ρ_0 / (2 * M_g) := by
      have h1 : dist (M.log p q) 0 < ρ_0 / (2 * M_g) := Metric.ball_subset_ball (min_le_right _ _) hlog_rl
      simpa [dist_zero_right] using h1
    calc M.gnorm p (M.log p q) ≤ M_g * ‖M.log p q‖ := (hmbd p hp_rm _).2
      _ < M_g * (ρ_0 / (2 * M_g)) := mul_lt_mul_of_pos_left hnorm_lt hM_g
      _ = ρ_0 / 2 := by field_simp [hM_g.ne']
  have hrev_eq : M.ξExt q (M.log q p) 1 = -M.log p q := by
    have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball (hrn_rm.trans hrm_rg) hp
    have hv_rg : M.log p q ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball hre_rg hlog_re
    obtain ⟨htgt_g, hU_g, _, _, hrev_src⟩ := hrg p hp_rg (M.log p q) hv_rg
    obtain ⟨_, hexp_rev, hξ_rev⟩ := M.geod_reverse htgt_g hU_g hrev_src
    rw [hexp_log] at hexp_rev hξ_rev
    set w : Euc n := M.ξExt p (M.log p q) 1
    have hgn_w : M.gnorm q (-w) < ρ_0 := by
      have hcs := M.geod_const_speed htgt_g hU_g (right_mem_Icc.mpr zero_le_one)
      rw [M.γExt_one htgt_g, hexp_log] at hcs
      have hgn_eq : M.gnorm q (-w) = M.gnorm p (M.log p q) := by
        simp only [gnorm, M.inner_neg_left, M.inner_neg_right, neg_neg, w, hcs]
      rw [hgn_eq]
      linarith
    have hlog_qp : M.log q p = -w := by
      have h1 := (hball_exp q hq (-w) hgn_w).2.2.2.1
      rwa [hexp_rev] at h1
    rw [hlog_qp]
    exact hξ_rev
  obtain ⟨_, _, _, _, hsymm_fd, _⟩ := hball_exp p hp (M.log p q) (by linarith)
  rw [hexp_log] at hsymm_fd
  exact ⟨htgt_E, hlog_re, hgn_half, hexp_log, hrev_eq, hsymm_fd⟩
end LocalMetric
end GeodesicFlow
end Hilbert5H1
namespace Hilbert5H1
open Metric Set Filter Topology MeasureTheory Manifold intervalIntegral
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical
section PullbackMetric
lemma pullback_metric_exists {n : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [hRB : Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [hCRB : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    (x₀ : X) :
    let φ := chartAt (Euc n) x₀
    let a₀ := φ x₀
    let g : Euc n → Fin n → Fin n → ℝ := fun y i j =>
      ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e i),
       (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e j)⟫
    ∃ r₁ > 0, ball a₀ r₁ ⊆ φ.target ∧
      (∀ i j, ContDiffOn ℝ 3 (fun y => g y i j) (ball a₀ r₁)) ∧
      (∀ y ∈ ball a₀ r₁, ∀ i j, g y i j = g y j i) ∧
      (∀ y ∈ ball a₀ r₁, ∀ u v : Euc n,
        ∑ i, ∑ j, g y i j * u.ofLp i * v.ofLp j =
          ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
           (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫) ∧
      (∀ y ∈ ball a₀ r₁, ∀ v : Euc n, v ≠ 0 →
        0 < ∑ i, ∑ j, g y i j * v.ofLp i * v.ofLp j) := by
  intro φ a₀ g
  obtain ⟨gX, hgX_mdiff, hgX_inner⟩ := hCRB.exists_contMDiff
  have hX := (contMDiffAt_hom_bundle _ (x₀ := x₀)).mp (hgX_mdiff x₀)
  let T := trivializationAt (Euc n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀
  let Gchart : X → Euc n →L[ℝ] Euc n →L[ℝ] ℝ := fun x =>
    ContinuousLinearMap.inCoordinates (Euc n) (TangentSpace (𝓡 n))
      (Euc n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀ x x₀ x (gX x)
  have hGchart_md : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ) ∞ Gchart x₀ := hX.2
  have hGchart_val : ∀ x ∈ φ.source, ∀ u v : Euc n,
      Gchart x u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x v⟫ := by
    intro x hx u v
    have hbx : x ∈ T.baseSet := by
      change x ∈ φ.source ∩ Set.univ
      exact ⟨hx, trivial⟩
    have hL : (T.continuousLinearMapAt ℝ x
        ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v =
        (gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u)
          ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x v) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbx]
      change (ContinuousLinearMap.inCoordinates (Euc n) (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X ℝ)
        x₀ x x₀ x ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v = _
      simp [ContinuousLinearMap.inCoordinates]
    have hGeq : Gchart x u v =
        (T.continuousLinearMapAt ℝ x
          ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v := by
      simp [Gchart, ContinuousLinearMap.inCoordinates, T]
    rw [hGeq, hL, ← hgX_inner]
  have hcomp_cd : ContDiffAt ℝ 3 (fun y : Euc n => Gchart (φ.symm y)) a₀ := by
    have hle : (3 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
      change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ) 3 Gchart x₀ := hGchart_md.of_le hle
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) 3 φ.symm a₀ := by
      have ha₀ : a₀ ∈ (extChartAt (𝓡 n) x₀).target := mem_extChartAt_target x₀
      have hOn := contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := (∞ : WithTop ℕ∞)) x₀ a₀ ha₀
      have hmem : (extChartAt (𝓡 n) x₀).target ∈ 𝓝 a₀ := by
        simpa [extChartAt_target] using φ.open_target.mem_nhds (mem_chart_target (Euc n) x₀)
      exact (hOn.contMDiffAt hmem).of_le hle
    have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ) 3 (Gchart ∘ φ.symm) a₀ := by
      have hsymm : φ.symm a₀ = x₀ := φ.left_inv (mem_chart_source (Euc n) x₀)
      exact (hsymm ▸ h1).comp a₀ h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  obtain ⟨u, hu_nhds, hu_cd⟩ := hcomp_cd.contDiffOn le_rfl (by simp)
  have hmem : u ∩ φ.target ∈ 𝓝 a₀ :=
    Filter.inter_mem hu_nhds (φ.open_target.mem_nhds (mem_chart_target (Euc n) x₀))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hmem
  have hr₁_tgt : ball a₀ r₁ ⊆ φ.target := fun y hy => (hr₁_sub hy).2
  have hr₁_u : ball a₀ r₁ ⊆ u := fun y hy => (hr₁_sub hy).1
  have hinner_eq : ∀ y ∈ ball a₀ r₁, ∀ u v : Euc n,
      ∑ i, ∑ j, g y i j * u.ofLp i * v.ofLp j =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫ := by
    intro y hy u v
    have hu_exp : u = ∑ i, u.ofLp i • LocalMetric.e i := by ext m; simp [LocalMetric.e, Pi.single_apply]
    have hv_exp : v = ∑ j, v.ofLp j • LocalMetric.e j := by ext m; simp [LocalMetric.e, Pi.single_apply]
    conv_rhs => rw [hu_exp, hv_exp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨r₁, hr₁, hr₁_tgt, ?_, ?_, hinner_eq, ?_⟩
  · intro i j
    have heval : ContDiffOn ℝ 3 (fun y => Gchart (φ.symm y) (LocalMetric.e i) (LocalMetric.e j)) (ball a₀ r₁) :=
      ((hu_cd.mono hr₁_u).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    refine heval.congr fun y hy => ?_
    exact (hGchart_val (φ.symm y) (φ.map_target (hr₁_tgt hy)) (LocalMetric.e i) (LocalMetric.e j)).symm
  · intro y _ i j; exact real_inner_comm _ _
  · intro y hy v hv
    rw [hinner_eq y hy v v]
    have hsrc : φ.symm y ∈ φ.source := φ.map_target (hr₁_tgt hy)
    have hne : (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v ≠ 0 := by
      intro h0
      have hinv := (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).continuousLinearMapAt_symmL
        (R := ℝ) (by simpa [TangentBundle.trivializationAt_baseSet] using hsrc) v
      rw [h0, map_zero] at hinv
      exact hv hinv.symm
    exact real_inner_self_pos.mpr hne
lemma chart_curve_enorm_eq {n : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    (x₀ : X) (M : LocalMetric n)
    (_hMa : M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt : ball M.a₀ M.r₁ ⊆ (chartAt (Euc n) x₀).target)
    (hinner : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {a b : ℝ} (hab : a < b) {η : ℝ → Euc n}
    (hη_cd : ContDiffOn ℝ 1 η (Icc a b))
    (hη_ball : ∀ t ∈ Icc a b, η t ∈ ball M.a₀ M.r₁)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) (Icc a b) t 1‖ₑ =
      ENNReal.ofReal (M.gnorm (η t) (derivWithin η (Icc a b) t)) := by
  let φ := chartAt (Euc n) x₀
  have hηt : η t ∈ ball M.a₀ M.r₁ := hη_ball t ht
  have hηt_tgt : η t ∈ (extChartAt (𝓡 n) x₀).target := by
    simpa [extChartAt_target] using htgt hηt
  have hsrc : φ.symm (η t) ∈ φ.source := φ.map_target (htgt hηt)
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t =
      (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm (range (𝓡 n)) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) η (Icc a b) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm hηt_tgt
    · rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact hη_cd.differentiableOn one_ne_zero t ht
    · intro s _; simp
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc hab t ht
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ η) (Icc a b) t 1 =
      (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm (η t)) (derivWithin η (Icc a b) t) := by
    have hcomp1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t 1 =
        (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm (range (𝓡 n)) (η t))
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) η (Icc a b) t 1) := by
      rw [hcomp, ContinuousLinearMap.comp_apply]
    change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t 1 = _
    rw [hcomp1]
    have hη1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) η (Icc a b) t 1 = derivWithin η (Icc a b) t := by
      rw [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]; rfl
    rw [hη1]
    have hsymm_eq := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x₀) (x := φ.symm (η t)) hsrc
    have hleft : extChartAt (𝓡 n) x₀ (φ.symm (η t)) = η t := by
      change φ (φ.symm (η t)) = η t; exact φ.right_inv (htgt hηt)
    rw [hleft] at hsymm_eq
    exact (congrArg (fun L : Euc n →L[ℝ] TangentSpace (𝓡 n) (φ.symm (η t)) =>
      L (derivWithin η (Icc a b) t)) hsymm_eq).symm
  rw [h1]
  have hnorm : ‖(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm (η t))
      (derivWithin η (Icc a b) t)‖ = M.gnorm (η t) (derivWithin η (Icc a b) t) := by
    rw [norm_eq_sqrt_real_inner, ← hinner (η t) hηt _ _]; rfl
  rw [← ofReal_norm, hnorm]
lemma dist_eq_gnorm_log {n : ℕ} (_hn : 0 < n) {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    [hRM : IsRiemannianManifold (𝓡 n) X]
    (x₀ : X) (M : LocalMetric n)
    (hMa : M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt : ball M.a₀ M.r₁ ⊆ (chartAt (Euc n) x₀).target)
    (hinner : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {r_g r_m r_e r_n ρ_0 m_g M_g : ℝ}
    (hr_g : 0 < r_g) (_hr_m : 0 < r_m) (_hr_e : 0 < r_e) (_hr_n : 0 < r_n) (hρ_0 : 0 < ρ_0)
    (hrm_lt : r_m < M.r₁) (hrn_re : r_n ≤ r_e) (hre_rm : r_e ≤ r_m) (hrm_rg : r_m ≤ r_g)
    (hm_g : 0 < m_g)
    (hmbd : ∀ y ∈ closedBall M.a₀ r_m, ∀ w : Euc n, m_g * ‖w‖ ≤ M.gnorm y w ∧ M.gnorm y w ≤ M_g * ‖w‖)
    (hrg : ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
      constPairL (p, v) ∈ M.psiHomeo.target ∧
      M.geod p v ∈ M.U_V ∧
      (∃ L : PathPair n ≃L[ℝ] PathPair n,
        (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
        HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), LocalMetric.scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
      LocalMetric.revPath (M.geod p v) ∈ M.psiHomeo.source)
    (hball_exp : ∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
      v ∈ ball (0 : Euc n) r_e ∧
      M.exp p v ∈ ball M.a₀ r_m ∧
      (p, M.exp p v) ∈ M.EHomeo.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m)
    (hball_log : ∀ p ∈ ball M.a₀ r_n, ∀ q ∈ ball M.a₀ r_n,
      (p, q) ∈ M.EHomeo.target ∧
      M.log p q ∈ ball (0 : Euc n) r_e ∧
      M.gnorm p (M.log p q) < ρ_0 / 2 ∧
      M.exp p (M.log p q) = q ∧
      M.ξExt q (M.log q p) 1 = -M.log p q ∧
      ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, q))
    {p q : Euc n} (hp : p ∈ ball M.a₀ r_n) (hq : q ∈ ball M.a₀ r_n) :
    dist ((chartAt (Euc n) x₀).symm p) ((chartAt (Euc n) x₀).symm q) = M.gnorm p (M.log p q) := by
  let φ := chartAt (Euc n) x₀
  obtain ⟨htgt_pq, hlog_re, hgn_half, hexp_log, _, _⟩ := hball_log p hp q hq
  set v : Euc n := M.log p q
  have hp_rm : p ∈ ball M.a₀ r_m := Metric.ball_subset_ball (hrn_re.trans hre_rm) hp
  have hp_r1 : p ∈ ball M.a₀ M.r₁ := Metric.ball_subset_ball hrm_lt.le hp_rm
  have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball hrm_rg hp_rm
  have hv_rg : v ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hlog_re
  obtain ⟨htgt_g, hU_g, _, _, _⟩ := hrg p hp_rg v hv_rg
  have hupper : dist (φ.symm p) (φ.symm q) ≤ M.gnorm p v := by
    have hγ_cd : ContDiffOn ℝ 1 (M.γExt p v) (Icc 0 1) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun t ht => (M.γExt_hasDerivAt htgt_g ht).differentiableAt.differentiableWithinAt, ?_⟩
      have heq : EqOn (derivWithin (M.γExt p v) (Icc 0 1)) (M.ξExt p v) (Icc 0 1) := fun t ht =>
        (M.γExt_hasDerivAt htgt_g ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have hξ_cont : ContinuousOn (M.ξExt p v) (Icc 0 1) := by
        have hc : Continuous (M.ξExt p v) :=
          continuous_const.sub (continuous_iff_continuousAt.mpr fun s =>
            (intFun_hasDerivAt (M.quadOp (M.geod p v)) s).continuousAt)
        exact hc.continuousOn
      exact hξ_cont.congr heq
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ M.r₁ := fun t ht =>
      Metric.ball_subset_ball hrm_lt.le ((hball_exp p hp v (by linarith)).2.2.2.2.2 t ht)
    have hcmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (φ.symm ∘ M.γExt p v) (Icc 0 1) := by
      refine (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).comp
        (contMDiffOn_iff_contDiffOn.mpr hγ_cd) fun t ht => ?_
      simpa [extChartAt_target] using htgt (hγ_ball t ht)
    have hed : edist (φ.symm p) (φ.symm q) ≤ pathELength (𝓡 n) (φ.symm ∘ M.γExt p v) 0 1 := by
      rw [hRM.out]
      exact riemannianEDist_le_pathELength hcmd
        (by simp [M.γExt_zero]) (by simp [M.γExt_one htgt_g, hexp_log]) zero_le_one
    have hlen : pathELength (𝓡 n) (φ.symm ∘ M.γExt p v) 0 1 = ENNReal.ofReal (M.gnorm p v) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      have hcongr : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ M.γExt p v) (Icc 0 1) t 1‖ₑ =
            ENNReal.ofReal (M.gnorm p v) := fun t ht => by
        rw [chart_curve_enorm_eq x₀ M hMa htgt hinner zero_lt_one hγ_cd hγ_ball ht]
        have hder : derivWithin (M.γExt p v) (Icc 0 1) t = M.ξExt p v t :=
          (M.γExt_hasDerivAt htgt_g ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [hder]
        congr 1
        simp only [LocalMetric.gnorm, M.geod_const_speed htgt_g hU_g ht]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [hlen, edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (M.gnorm_nonneg _ _)).mp hed
  have hlower : M.gnorm p v ≤ dist (φ.symm p) (φ.symm q) := by
    by_contra hlt
    push Not at hlt
    let L' : ℝ := (dist (φ.symm p) (φ.symm q) + M.gnorm p v) / 2
    have hL'_gt : dist (φ.symm p) (φ.symm q) < L' := by dsimp [L']; linarith
    have hL'_lt : L' < M.gnorm p v := by dsimp [L']; linarith
    have hL'_pos : 0 < L' := lt_of_le_of_lt dist_nonneg hL'_gt
    have hed_lt : riemannianEDist (𝓡 n) (φ.symm p) (φ.symm q) < ENNReal.ofReal L' := by
      rw [← hRM.out, edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff hL'_pos |>.mpr hL'_gt
    obtain ⟨γ, hγ0, hγ1, hγ_cmd_glob, hγ_len, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hed_lt zero_lt_one
    have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) := hγ_cmd_glob.contMDiffOn
    let V_p : Set (Euc n) := M.exp p '' {w : Euc n | M.gnorm p w < ρ_0}
    let W_p : Set X := φ.symm '' V_p
    have hVp_sub : V_p ⊆ ball M.a₀ r_m := by
      rintro y ⟨w, hw, rfl⟩; exact (hball_exp p hp w hw).2.1
    have hVp_open : IsOpen V_p := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨w, hw, rfl⟩
      obtain ⟨_, _, htgt_y, hlog_y, _, _⟩ := hball_exp p hp w hw
      have hcont_log : ContinuousAt (fun z : Euc n => M.gnorm p (M.log p z)) (M.exp p w) := by
        have h1 : ContinuousAt (fun z : Euc n => M.log p z) (M.exp p w) :=
          continuous_snd.continuousAt.comp
            ((M.EHomeo.continuousAt_symm htgt_y).comp (continuousAt_const.prodMk continuousAt_id))
        have h2 : Continuous (fun u : Euc n => M.gnorm p u) := by
          refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous
        exact h2.continuousAt.comp h1
      have hnhds1 : (fun z : Euc n => (p, z)) ⁻¹' M.EHomeo.target ∈ 𝓝 (M.exp p w) :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (M.EHomeo.open_target.mem_nhds htgt_y)
      have hnhds2 : (fun z : Euc n => M.gnorm p (M.log p z)) ⁻¹' Iio ρ_0 ∈ 𝓝 (M.exp p w) :=
        hcont_log.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rwa [hlog_y]))
      filter_upwards [Filter.inter_mem hnhds1 hnhds2] with z ⟨hz_tgt, hz_gn⟩
      have hfst : (M.EHomeo.symm (p, z)).1 = p := congrArg Prod.fst (M.EHomeo.right_inv hz_tgt)
      have hexp_z : M.exp p (M.log p z) = z := by
        have h1 := M.EHomeo.right_inv hz_tgt
        have h2 : M.EHomeo.symm (p, z) = (p, M.log p z) := Prod.ext hfst rfl
        rw [h2] at h1
        exact congrArg Prod.snd h1
      exact ⟨M.log p z, hz_gn, hexp_z⟩
    have hWp_open : IsOpen W_p := by
      have hsub_tgt : V_p ⊆ φ.target := hVp_sub.trans ((Metric.ball_subset_ball hrm_lt.le).trans htgt)
      have heq : W_p = φ.source ∩ φ ⁻¹' V_p := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨φ.map_target (hsub_tgt hy), by simpa [φ.right_inv (hsub_tgt hy)] using hy⟩
        · rintro ⟨hx, hφx⟩
          exact ⟨φ x, hφx, φ.left_inv hx⟩
      rw [heq]
      exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hVp_open
    have hradial_bound : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) b, γ t ∈ W_p) →
        M.gnorm p (M.log p (φ (γ b))) ≤ L' := by
      intro b hb hγ_in
      rcases hb.1.eq_or_lt with rfl | hb_pos
      · have hφ0 : φ (γ 0) = p := by rw [hγ0]; exact φ.right_inv (htgt hp_r1)
        have hlog_pp : M.log p p = 0 := by
          have h1 := (hball_exp p hp 0 (by simpa [M.gnorm_zero] using hρ_0)).2.2.2.1
          have h0 : M.exp p 0 = p := by
            have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
            have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
            have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
              ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
            simpa [M.γExt_zero] using hhom
          rwa [h0] at h1
        rw [hφ0, hlog_pp, M.gnorm_zero]; exact hL'_pos.le
      let η : ℝ → Euc n := φ ∘ γ
      have hη_in_Vp : ∀ t ∈ Icc (0 : ℝ) b, η t ∈ V_p := fun t ht => by
        obtain ⟨y, hy, hxy⟩ := hγ_in t ht
        have hy_tgt : y ∈ φ.target := htgt (Metric.ball_subset_ball hrm_lt.le (hVp_sub hy))
        change φ (γ t) ∈ V_p; rw [← hxy, φ.right_inv hy_tgt]; exact hy
      have hη_ball : ∀ t ∈ Icc (0 : ℝ) b, η t ∈ ball M.a₀ M.r₁ := fun t ht =>
        Metric.ball_subset_ball hrm_lt.le (hVp_sub (hη_in_Vp t ht))
      have hγ_src : ∀ t ∈ Icc (0 : ℝ) b, γ t ∈ φ.source := fun t ht => by
        obtain ⟨y, hy, hxy⟩ := hγ_in t ht
        rw [← hxy]; exact φ.map_target (htgt (Metric.ball_subset_ball hrm_lt.le (hVp_sub hy)))
      have hη_cd : ContDiffOn ℝ 1 η (Icc 0 b) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓡 n) (x := x₀)).comp
          (hγ_cmd.mono (Icc_subset_Icc_right hb.2)) fun t ht => by simpa [extChartAt_source] using hγ_src t ht
      let u : ℝ → Euc n := fun t => M.log p (η t)
      have hu_prop : ∀ t ∈ Icc (0 : ℝ) b, M.gnorm p (u t) < ρ_0 ∧ M.exp p (u t) = η t ∧
          (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
            HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, η t)) := by
        intro t ht
        obtain ⟨w, hw, hwy⟩ := hη_in_Vp t ht
        obtain ⟨_, _, _, hlog_w, hsymm_w, _⟩ := hball_exp p hp w hw
        have huw : u t = w := by simp only [u, ← hwy, hlog_w]
        rw [huw]; exact ⟨hw, hwy, by rwa [hwy] at hsymm_w⟩
      have hu_deriv : ∀ t ∈ Icc (0 : ℝ) b, ∃ u' : Euc n,
          HasDerivWithinAt u u' (Icc 0 b) t ∧
          fderiv ℝ (M.exp p) (u t) u' = derivWithin η (Icc 0 b) t := by
        intro t ht
        obtain ⟨hu_gn, hu_exp, LE, hLE⟩ := hu_prop t ht
        have hη_d : HasDerivWithinAt η (derivWithin η (Icc 0 b) t) (Icc 0 b) t :=
          (hη_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
        have hpair_d : HasDerivWithinAt (fun s => (p, η s)) ((0 : Euc n), derivWithin η (Icc 0 b) t) (Icc 0 b) t :=
          (hasDerivWithinAt_const t (Icc 0 b) p).prodMk hη_d
        have hlog_fd : HasFDerivAt (fun y : Euc n => M.log p y)
            ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
              ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) (η t) := by
          have h1 := hLE.hasFDerivAt.comp (η t)
            ((hasFDerivAt_const p (η t)).prodMk (hasFDerivAt_id (η t)))
          have h2 := (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp (η t) h1
          have hL : ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
              ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                ((0 : Euc n →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n))))) =
              ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
                ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                  (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) :=
            ContinuousLinearMap.ext fun _ => rfl
          rwa [hL] at h2
        let u' : Euc n := (LE.symm (0, derivWithin η (Icc 0 b) t)).2
        have hud : HasDerivWithinAt u u' (Icc 0 b) t := hlog_fd.comp_hasDerivWithinAt t hη_d
        refine ⟨u', hud, ?_⟩
        have hu_re : u t ∈ ball (0 : Euc n) r_e := (hball_exp p hp (u t) hu_gn).1
        have hu_rg : u t ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hu_re
        have hexp_fd : HasFDerivAt (M.exp p) (fderiv ℝ (M.exp p) (u t)) (u t) :=
          (M.gauss_lemma hrg hp_rg hu_rg u').1.hasFDerivAt
        have hcomp_d : HasDerivWithinAt (fun s => M.exp p (u s)) (fderiv ℝ (M.exp p) (u t) u') (Icc 0 b) t :=
          hexp_fd.comp_hasDerivWithinAt t hud
        have hcomp_eq : HasDerivWithinAt η (fderiv ℝ (M.exp p) (u t) u') (Icc 0 b) t :=
          hcomp_d.congr (fun s hs => (hu_prop s hs).2.1.symm) (hu_exp.symm)
        exact (uniqueDiffOn_Icc hb_pos t ht).eq_deriv _ hcomp_eq hη_d
      suffices hε_bd : ∀ ε > 0, M.gnorm p (u b) ≤ L' + ε by
        by_contra hgt; push Not at hgt
        change L' < M.gnorm p (u b) at hgt
        have h1 := hε_bd ((M.gnorm p (u b) - L') / 2) (by linarith)
        linarith
      intro ε hε
      let fε : ℝ → ℝ := fun t => Real.sqrt (M.inner p (u t) (u t) + ε ^ 2)
      have hfε_deriv : ∀ t ∈ Icc (0 : ℝ) b, ∃ d : ℝ,
          HasDerivWithinAt fε d (Icc 0 b) t ∧ d ≤ M.gnorm (η t) (derivWithin η (Icc 0 b) t) := by
        intro t ht
        obtain ⟨u', hu', hexp_u'⟩ := hu_deriv t ht
        obtain ⟨hu_gn, hu_exp, _⟩ := hu_prop t ht
        have hu_re : u t ∈ ball (0 : Euc n) r_e := (hball_exp p hp (u t) hu_gn).1
        have hu_rg : u t ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hu_re
        obtain ⟨_, hrad, hgauss⟩ := M.gauss_lemma hrg hp_rg hu_rg u'
        have hinner_d : HasDerivWithinAt (fun s => M.inner p (u s) (u s) + ε ^ 2)
            (2 * M.inner p (u t) u') (Icc 0 b) t := by
          have hcoord : ∀ i : Fin n, HasDerivWithinAt (fun s => (u s).ofLp i) (u'.ofLp i) (Icc 0 b) t :=
            fun i => (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu'
          have hsum : HasDerivWithinAt (fun s => M.inner p (u s) (u s))
              (∑ i, ∑ j, (M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j))
              (Icc 0 b) t := by
            refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
            have h1 := ((hasDerivWithinAt_const t (Icc 0 b) (M.g p i j)).fun_mul (hcoord i)).fun_mul (hcoord j)
            refine h1.congr_deriv ?_; ring
          have hval : ∑ i, ∑ j, (M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j) =
              2 * M.inner p (u t) u' := by
            have h1 : ∑ i, ∑ j, (M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j) =
                M.inner p u' (u t) + M.inner p (u t) u' := by
              simp only [LocalMetric.inner, ← Finset.sum_add_distrib]
            rw [h1, M.inner_symm hp_r1 u' (u t)]; ring
          rw [hval] at hsum
          exact hsum.add_const (ε ^ 2)
        have hpos_arg : 0 < M.inner p (u t) (u t) + ε ^ 2 := by
          linarith [M.inner_nonneg hp_r1 (u t), sq_pos_of_pos hε]
        have hsqrt_d : HasDerivWithinAt fε ((2 * M.inner p (u t) u') / (2 * fε t)) (Icc 0 b) t :=
          hinner_d.sqrt hpos_arg.ne'
        refine ⟨(2 * M.inner p (u t) u') / (2 * fε t), hsqrt_d, ?_⟩
        have hfε_pos : 0 < fε t := Real.sqrt_pos.mpr hpos_arg
        have hgn_le_fε : M.gnorm p (u t) ≤ fε t :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hinner_eq_g : M.inner p (u t) u' =
            M.inner (η t) (M.ξExt p (u t) 1) (derivWithin η (Icc 0 b) t) := by
          rw [← hgauss, hrad, hu_exp, hexp_u']
        have hcs : M.inner p (u t) u' ≤ M.gnorm p (u t) * M.gnorm (η t) (derivWithin η (Icc 0 b) t) := by
          rw [hinner_eq_g]
          have h1 := (le_abs_self _).trans (M.inner_le_gnorm_mul (hη_ball t ht)
            (M.ξExt p (u t) 1) (derivWithin η (Icc 0 b) t))
          obtain ⟨htgt_u, hU_u, _, _, _⟩ := hrg p hp_rg (u t) hu_rg
          have hcs_u := M.geod_const_speed htgt_u hU_u (right_mem_Icc.mpr zero_le_one)
          rw [M.γExt_one htgt_u, hu_exp] at hcs_u
          have hgn_ξ : M.gnorm (η t) (M.ξExt p (u t) 1) = M.gnorm p (u t) := by
            simp only [LocalMetric.gnorm, hcs_u]
          rwa [hgn_ξ] at h1
        rw [div_le_iff₀ (by positivity : 0 < 2 * fε t)]
        calc 2 * M.inner p (u t) u'
            ≤ 2 * (M.gnorm p (u t) * M.gnorm (η t) (derivWithin η (Icc 0 b) t)) := by linarith
          _ ≤ 2 * (fε t * M.gnorm (η t) (derivWithin η (Icc 0 b) t)) := by
              gcongr; exact M.gnorm_nonneg _ _
          _ = M.gnorm (η t) (derivWithin η (Icc 0 b) t) * (2 * fε t) := by ring
      let spd : ℝ → ℝ := fun t => M.gnorm (η t) (derivWithin η (Icc 0 b) t)
      have hspd_cont : ContinuousOn spd (Icc 0 b) := by
        have hη'_cont : ContinuousOn (derivWithin η (Icc 0 b)) (Icc 0 b) :=
          ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb_pos)).mp hη_cd).2
        refine Real.continuous_sqrt.comp_continuousOn ?_
        refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
        have hg_c : ContinuousOn (fun t => M.g (η t) i j) (Icc 0 b) :=
          (M.hg_smooth i j).continuousOn.comp hη_cd.continuousOn hη_ball
        have hvi : ContinuousOn (fun t => (derivWithin η (Icc 0 b) t).ofLp i) (Icc 0 b) :=
          (EuclideanSpace.proj i).continuous.comp_continuousOn hη'_cont
        have hvj : ContinuousOn (fun t => (derivWithin η (Icc 0 b) t).ofLp j) (Icc 0 b) :=
          (EuclideanSpace.proj j).continuous.comp_continuousOn hη'_cont
        exact (hg_c.mul hvi).mul hvj
      let spdExt : ℝ → ℝ := fun t => spd (Set.projIcc 0 b hb_pos.le t : ℝ)
      have hspdExt_cont : Continuous spdExt :=
        hspd_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
          (Set.projIcc 0 b hb_pos.le t).2
      let G : ℝ → ℝ := fun t => (∫ s in (0 : ℝ)..t, spdExt s) - fε t
      have hG_mono : MonotoneOn G (Icc 0 b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
        · have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, spdExt s) (Icc 0 b) :=
            (continuous_iff_continuousAt.mpr fun t =>
              (intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
                (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt).continuousAt).continuousOn
          have h2 : ContinuousOn fε (Icc 0 b) := fun t ht =>
            let ⟨_, hd, _⟩ := hfε_deriv t ht; hd.continuousWithinAt
          exact h1.sub h2
        · intro t ht
          rw [interior_Icc] at ht
          have htI : t ∈ Icc (0 : ℝ) b := ⟨ht.1.le, ht.2.le⟩
          obtain ⟨d, hd, _⟩ := hfε_deriv t htI
          have hG_d : HasDerivAt G (spdExt t - d) t := by
            have h1 := intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
              (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt
            exact h1.sub ((hd.mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
          exact hG_d.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htI : t ∈ Icc (0 : ℝ) b := ⟨ht.1.le, ht.2.le⟩
          obtain ⟨d, hd, hd_le⟩ := hfε_deriv t htI
          have hG_d : HasDerivAt G (spdExt t - d) t := by
            have h1 := intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
              (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt
            exact h1.sub ((hd.mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
          rw [hG_d.deriv]
          have hproj : spdExt t = spd t := by simp [spdExt, Set.projIcc_of_mem hb_pos.le htI]
          rw [hproj]; linarith
      have hG0b : G 0 ≤ G b := hG_mono (left_mem_Icc.mpr hb_pos.le) (right_mem_Icc.mpr hb_pos.le) hb_pos.le
      have hG0 : G 0 = -ε := by
        have hφ0 : φ (γ 0) = p := by rw [hγ0]; exact φ.right_inv (htgt hp_r1)
        have hu0 : u 0 = 0 := by
          change M.log p (φ (γ 0)) = 0; rw [hφ0]
          have h1 := (hball_exp p hp 0 (by simpa [M.gnorm_zero] using hρ_0)).2.2.2.1
          have h0 : M.exp p 0 = p := by
            have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
            have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
            have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
              ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
            simpa [M.γExt_zero] using hhom
          rwa [h0] at h1
        simp [G, fε, hu0, M.inner_zero_left, Real.sqrt_sq hε.le]
      have hint_le_L' : ∫ s in (0 : ℝ)..b, spdExt s ≤ L' := by
        have hofReal : ENNReal.ofReal (∫ s in (0 : ℝ)..b, spdExt s) = pathELength (𝓡 n) γ 0 b := by
          have hcongr_γ : pathELength (𝓡 n) γ 0 b = pathELength (𝓡 n) (φ.symm ∘ η) 0 b := by
            refine pathELength_congr fun t ht => ?_
            exact (φ.left_inv (hγ_src t ht)).symm
          rw [hcongr_γ, pathELength_eq_lintegral_mfderivWithin_Icc]
          have h1 : ∀ t ∈ Icc (0 : ℝ) b,
              ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ η) (Icc 0 b) t 1‖ₑ =
                ENNReal.ofReal (spdExt t) := fun t ht => by
            rw [chart_curve_enorm_eq x₀ M hMa htgt hinner hb_pos hη_cd hη_ball ht]
            simp [spdExt, spd, Set.projIcc_of_mem hb_pos.le ht]
          rw [setLIntegral_congr_fun measurableSet_Icc h1,
            ← ofReal_integral_eq_lintegral_ofReal (hspdExt_cont.integrableOn_Icc)
              (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
                simp only [spdExt, spd, Set.projIcc_of_mem hb_pos.le ht]; exact M.gnorm_nonneg _ _),
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hb_pos.le]
        have hle_e : ENNReal.ofReal (∫ s in (0 : ℝ)..b, spdExt s) ≤ ENNReal.ofReal L' := by
          rw [hofReal]
          exact (pathELength_mono le_rfl hb.2).trans hγ_len.le
        exact (ENNReal.ofReal_le_ofReal_iff hL'_pos.le).mp hle_e
      have hgn_le_fε : M.gnorm p (u b) ≤ fε b := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      dsimp [G] at hG0b
      linarith
    have hL'_lt_ρ : L' < ρ_0 := by linarith
    let B_L' : Set (Euc n) := {w : Euc n | M.gnorm p w ≤ L'}
    have hBL'_comp : IsCompact B_L' := by
      have hsub : B_L' ⊆ closedBall (0 : Euc n) (L' / m_g) := fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hm_g, mul_comm]
        exact (hmbd p (Metric.ball_subset_closedBall hp_rm) w).1.trans hw
      have hclosed : IsClosed B_L' := by
        have hc : Continuous (fun w : Euc n => M.gnorm p w) := by
          refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous
        exact isClosed_Iic.preimage hc
      exact (isCompact_closedBall (0 : Euc n) (L' / m_g)).of_isClosed_subset hclosed hsub
    let K_p : Set X := φ.symm '' (M.exp p '' B_L')
    have hKp_sub_Wp : K_p ⊆ W_p := by
      rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨M.exp p w, ⟨w, lt_of_le_of_lt hw hL'_lt_ρ, rfl⟩, rfl⟩
    have hKp_closed : IsClosed K_p := by
      have hexp_cont : ContinuousOn (M.exp p) B_L' := fun w hw => by
        have hw_ρ : M.gnorm p w < ρ_0 := lt_of_le_of_lt hw hL'_lt_ρ
        have hw_re : w ∈ ball (0 : Euc n) r_e := (hball_exp p hp w hw_ρ).1
        have hw_rg : w ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hw_re
        exact (M.gauss_lemma hrg hp_rg hw_rg 0).1.continuousAt.continuousWithinAt
      have hφs_cont : ContinuousOn φ.symm (M.exp p '' B_L') :=
        φ.continuousOn_invFun.mono fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hy
          exact htgt (Metric.ball_subset_ball hrm_lt.le (hball_exp p hp w (lt_of_le_of_lt hw hL'_lt_ρ)).2.1)
      exact ((hBL'_comp.image_of_continuousOn hexp_cont).image_of_continuousOn hφs_cont).isClosed
    let A : Set ℝ := γ ⁻¹' K_p
    have h0_mem : 0 ∈ A := by
      show γ 0 ∈ K_p
      rw [hγ0]
      have h0 : M.exp p 0 = p := by
        have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
        have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
        have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
          ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
        simpa [M.γExt_zero] using hhom
      exact ⟨p, ⟨0, by simp [B_L', M.gnorm_zero, hL'_pos.le], h0⟩, rfl⟩
    have hA_closed : IsClosed (A ∩ Icc 0 1) :=
      (hKp_closed.preimage hγ_cmd_glob.continuous).inter isClosed_Icc
    have hIcc_sub_A : Icc (0 : ℝ) 1 ⊆ A := by
      apply hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0_mem
      intro t₁ ht₁ ht₁_mem
      have hγt₁_W : γ t₁ ∈ W_p := hKp_sub_Wp (ht₁_mem (right_mem_Icc.mpr ht₁.1))
      have hnhds : γ ⁻¹' W_p ∈ 𝓝 t₁ :=
        hγ_cmd_glob.continuous.continuousAt.preimage_mem_nhds (hWp_open.mem_nhds hγt₁_W)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      have hmem_gt : Ioo t₁ (min 1 (t₁ + δ)) ∈ 𝓝[>] t₁ :=
        Ioo_mem_nhdsGT (lt_min ht₁.2 (by linarith))
      filter_upwards [hmem_gt] with b hb
      have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans hb.1.le, hb.2.le.trans (min_le_left _ _)⟩
      have hγ_in_b : ∀ t ∈ Icc (0 : ℝ) b, γ t ∈ W_p := fun t ht => by
        by_cases hle : t ≤ t₁
        · exact hKp_sub_Wp (ht₁_mem ⟨ht.1, hle⟩)
        · push Not at hle
          have hdist : dist t t₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have hb_lt : b < t₁ + δ := lt_of_lt_of_le hb.2 (min_le_right _ _)
            linarith [ht.2]
          exact hδ_sub hdist
      have hgn_le := hradial_bound b hb01 hγ_in_b
      obtain ⟨y, ⟨w, hw, rfl⟩, hxy⟩ := hγ_in_b b (right_mem_Icc.mpr hb01.1)
      have hy_tgt : M.exp p w ∈ φ.target := htgt (Metric.ball_subset_ball hrm_lt.le (hball_exp p hp w hw).2.1)
      have hφb : φ (γ b) = M.exp p w := by rw [← hxy, φ.right_inv hy_tgt]
      have hlog_b : M.log p (φ (γ b)) = w := by rw [hφb]; exact (hball_exp p hp w hw).2.2.2.1
      rw [hlog_b] at hgn_le
      exact ⟨M.exp p w, ⟨w, hgn_le, rfl⟩, hxy⟩
    have hγ_all_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W_p := fun t ht => hKp_sub_Wp (hIcc_sub_A ht)
    have hb1 := hradial_bound 1 (right_mem_Icc.mpr zero_le_one) hγ_all_in
    have hφ1 : φ (γ 1) = q := by
      rw [hγ1]; exact φ.right_inv (htgt (Metric.ball_subset_ball hrm_lt.le (Metric.ball_subset_ball (hrn_re.trans hre_rm) hq)))
    rw [hφ1] at hb1
    linarith
  exact le_antisymm hupper hlower
end PullbackMetric
end Hilbert5H1
namespace Hilbert5H1
open Metric Set Filter Topology MeasureTheory Manifold intervalIntegral
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical
section MainProof
lemma sq_dist_hasDerivAt_line {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X]
    (x₀ : X) (M : LocalMetric n)
    (hMa : M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt : ball M.a₀ M.r₁ ⊆ (chartAt (Euc n) x₀).target)
    (hinner : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {r_g r_m r_e r_n ρ_0 m_g M_g : ℝ}
    (hr_g : 0 < r_g) (hr_m : 0 < r_m) (hr_e : 0 < r_e) (hr_n : 0 < r_n) (hρ_0 : 0 < ρ_0)
    (hrm_lt : r_m < M.r₁) (hrn_re : r_n ≤ r_e) (hre_rm : r_e ≤ r_m) (hrm_rg : r_m ≤ r_g)
    (hm_g : 0 < m_g)
    (hmbd : ∀ y ∈ closedBall M.a₀ r_m, ∀ w : Euc n, m_g * ‖w‖ ≤ M.gnorm y w ∧ M.gnorm y w ≤ M_g * ‖w‖)
    (hrg : ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
      constPairL (p, v) ∈ M.psiHomeo.target ∧
      M.geod p v ∈ M.U_V ∧
      (∃ L : PathPair n ≃L[ℝ] PathPair n,
        (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
        HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), LocalMetric.scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
      LocalMetric.revPath (M.geod p v) ∈ M.psiHomeo.source)
    (hball_exp : ∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
      v ∈ ball (0 : Euc n) r_e ∧
      M.exp p v ∈ ball M.a₀ r_m ∧
      (p, M.exp p v) ∈ M.EHomeo.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m)
    (hball_log : ∀ p ∈ ball M.a₀ r_n, ∀ q ∈ ball M.a₀ r_n,
      (p, q) ∈ M.EHomeo.target ∧
      M.log p q ∈ ball (0 : Euc n) r_e ∧
      M.gnorm p (M.log p q) < ρ_0 / 2 ∧
      M.exp p (M.log p q) = q ∧
      M.ξExt q (M.log q p) 1 = -M.log p q ∧
      ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, q))
    {q x h : Euc n} {t : ℝ} (hq : q ∈ ball M.a₀ r_n) (hpt : x + t • h ∈ ball M.a₀ r_n) :
    HasDerivAt (fun s : ℝ => dist ((chartAt (Euc n) x₀).symm (x + s • h)) ((chartAt (Euc n) x₀).symm q) ^ 2)
      (-2 * M.inner (x + t • h) (M.log (x + t • h) q) h) t := by
  let p : Euc n := x + t • h
  have hp : p ∈ ball M.a₀ r_n := hpt
  have hq_rm : q ∈ ball M.a₀ r_m := Metric.ball_subset_ball (hrn_re.trans hre_rm) hq
  have hq_r1 : q ∈ ball M.a₀ M.r₁ := Metric.ball_subset_ball hrm_lt.le hq_rm
  have hq_rg : q ∈ ball M.a₀ r_g := Metric.ball_subset_ball hrm_rg hq_rm
  obtain ⟨_, hlog_qp_re, _, hexp_qp, _, LE, hLE⟩ := hball_log q hq p hp
  have hrev_qp : M.ξExt q (M.log q p) 1 = -M.log p q := (hball_log p hp q hq).2.2.2.2.1
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    have h1 := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const h)
    rwa [one_smul, zero_add] at h1
  have hlog_fd : HasFDerivAt (fun y : Euc n => M.log q y)
      ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) p := by
    have h1 := hLE.hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
    have h2 := (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp p h1
    have hL : ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          ((0 : Euc n →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n))))) =
        ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
          ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
            (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) :=
      ContinuousLinearMap.ext fun _ => rfl
    rwa [hL] at h2
  let u' : Euc n := (LE.symm (0, h)).2
  have hu_d : HasDerivAt (fun s : ℝ => M.log q (x + s • h)) u' t := by
    simpa [Function.comp_def] using hlog_fd.comp_hasDerivAt t hline
  have hv_rg : M.log q p ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hlog_qp_re
  obtain ⟨hexp_sfd, hrad, hgauss⟩ := M.gauss_lemma hrg hq_rg hv_rg u'
  have hexp_u' : fderiv ℝ (M.exp q) (M.log q p) u' = h := by
    have hcomp_d : HasDerivAt (fun s : ℝ => M.exp q (M.log q (x + s • h)))
        (fderiv ℝ (M.exp q) (M.log q p) u') t := by
      simpa [Function.comp_def] using hexp_sfd.hasFDerivAt.comp_hasDerivAt t hu_d
    have hev : (fun s : ℝ => M.exp q (M.log q (x + s • h))) =ᶠ[𝓝 t] (fun s : ℝ => x + s • h) := by
      have hmem : (fun s : ℝ => x + s • h) ⁻¹' ball M.a₀ r_n ∈ 𝓝 t :=
        hline.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)
      filter_upwards [hmem] with s hs
      exact (hball_log q hq (x + s • h) hs).2.2.2.1
    exact (hcomp_d.congr_of_eventuallyEq hev.symm).unique hline
  have hinner_d : HasDerivAt (fun s : ℝ => M.inner q (M.log q (x + s • h)) (M.log q (x + s • h)))
      (2 * M.inner q (M.log q p) u') t := by
    have hcoord : ∀ i : Fin n, HasDerivAt (fun s => (M.log q (x + s • h)).ofLp i) (u'.ofLp i) t :=
      fun i => (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_d
    have hsum : HasDerivAt (fun s => M.inner q (M.log q (x + s • h)) (M.log q (x + s • h)))
        (∑ i, ∑ j, (M.g q i j * u'.ofLp i * (M.log q p).ofLp j +
          M.g q i j * (M.log q p).ofLp i * u'.ofLp j)) t := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have h1 := ((hasDerivAt_const t (M.g q i j)).fun_mul (hcoord i)).fun_mul (hcoord j)
      refine h1.congr_deriv ?_; ring
    have hval : ∑ i, ∑ j, (M.g q i j * u'.ofLp i * (M.log q p).ofLp j +
          M.g q i j * (M.log q p).ofLp i * u'.ofLp j) = 2 * M.inner q (M.log q p) u' := by
      have h1 : ∑ i, ∑ j, (M.g q i j * u'.ofLp i * (M.log q p).ofLp j +
            M.g q i j * (M.log q p).ofLp i * u'.ofLp j) =
          M.inner q u' (M.log q p) + M.inner q (M.log q p) u' := by
        simp only [LocalMetric.inner, ← Finset.sum_add_distrib]
      rw [h1, M.inner_symm hq_r1 u' (M.log q p)]; ring
    rwa [hval] at hsum
  have hval_eq : 2 * M.inner q (M.log q p) u' = -2 * M.inner p (M.log p q) h := by
    rw [← hgauss, hrad, hexp_qp, hexp_u', hrev_qp, M.inner_neg_left]; ring
  rw [hval_eq] at hinner_d
  have hev_F : (fun s : ℝ => dist ((chartAt (Euc n) x₀).symm (x + s • h)) ((chartAt (Euc n) x₀).symm q) ^ 2) =ᶠ[𝓝 t]
      (fun s : ℝ => M.inner q (M.log q (x + s • h)) (M.log q (x + s • h))) := by
    have hmem : (fun s : ℝ => x + s • h) ⁻¹' ball M.a₀ r_n ∈ 𝓝 t :=
      hline.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)
    filter_upwards [hmem] with s hs
    rw [dist_comm, dist_eq_gnorm_log hn x₀ M hMa htgt hinner hr_g hr_m hr_e hr_n hρ_0
      hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log hq hs,
      M.gnorm_sq hq_r1]
  exact hinner_d.congr_of_eventuallyEq hev_F
lemma h1_zero (X : Type*) [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (Euc 0) X] :
    ∃ (k : ℕ) (p : Fin (k + 1) → X) (R c : Fin (k + 1) → ℝ) (δ : ℝ),
      (∀ i, 0 < R i) ∧ (∀ i, 0 < c i) ∧ 0 < δ ∧
      (∀ i, IsCompact (Metric.closedBall (p i) (R i))) ∧
      (∀ i, ∀ x ∈ Metric.closedBall (p i) (R i), ∀ y ∈ Metric.closedBall (p i) (R i),
        ∃ m : X, ∀ z ∈ Metric.closedBall (p i) (R i),
          (dist m z) ^ 2 ≤ ((dist x z) ^ 2 + (dist y z) ^ 2) / 2 - c i * (dist x y) ^ 2) ∧
      (∀ q : Fin (k + 1) → X, (∀ i, q i ∈ Metric.closedBall (p i) (R i)) →
        Set.InjOn (fun x : X ↦ fun i : Fin (k + 1) ↦ dist x (q i)) (Metric.ball (q 0) δ)) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  have hsub : ∀ x : X, x = x₀ := by
    have hopen : IsOpen ({x₀} : Set X) := by
      have heq : (chartAt (Euc 0) x₀).source = {x₀} := by
        ext x; constructor
        · intro hx
          have h1 : chartAt (Euc 0) x₀ x = chartAt (Euc 0) x₀ x₀ := Subsingleton.elim _ _
          exact (chartAt (Euc 0) x₀).injOn hx (mem_chart_source (Euc 0) x₀) h1
        · rintro rfl; exact mem_chart_source (Euc 0) _
      rw [← heq]; exact (chartAt (Euc 0) x₀).open_source
    have huniv : ({x₀} : Set X) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ ⟨x₀, rfl⟩
    intro x
    have hx : x ∈ ({x₀} : Set X) := by rw [huniv]; trivial
    exact hx
  refine ⟨0, fun _ => x₀, fun _ => 1, fun _ => 1, 1,
    fun _ => zero_lt_one, fun _ => zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · intro _
    have heq : closedBall x₀ (1 : ℝ) = {x₀} := by
      ext x; simp [hsub x]
    rw [heq]; exact isCompact_singleton
  · intro _ x _ y _
    refine ⟨x₀, fun z _ => ?_⟩
    rw [hsub x, hsub y, hsub z]; simp
  · intro q _ x _ y _ _
    rw [hsub x, hsub y]
set_option maxHeartbeats 1200000 in
lemma h1_pos {n : ℕ} (hn : 0 < n) (X : Type*) [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X] :
    ∃ (k : ℕ) (p : Fin (k + 1) → X) (R c : Fin (k + 1) → ℝ) (δ : ℝ),
      (∀ i, 0 < R i) ∧ (∀ i, 0 < c i) ∧ 0 < δ ∧
      (∀ i, IsCompact (Metric.closedBall (p i) (R i))) ∧
      (∀ i, ∀ x ∈ Metric.closedBall (p i) (R i), ∀ y ∈ Metric.closedBall (p i) (R i),
        ∃ m : X, ∀ z ∈ Metric.closedBall (p i) (R i),
          (dist m z) ^ 2 ≤ ((dist x z) ^ 2 + (dist y z) ^ 2) / 2 - c i * (dist x y) ^ 2) ∧
      (∀ q : Fin (k + 1) → X, (∀ i, q i ∈ Metric.closedBall (p i) (R i)) →
        Set.InjOn (fun x : X ↦ fun i : Fin (k + 1) ↦ dist x (q i)) (Metric.ball (q 0) δ)) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  let φ := chartAt (Euc n) x₀
  obtain ⟨r₁, hr₁, hr₁_tgt, hg_sm, hg_symm, hinner_eq, hg_pos⟩ := pullback_metric_exists (n := n) x₀
  let M : LocalMetric n :=
    { a₀ := φ x₀
      r₁ := r₁
      hr₁ := hr₁
      g := fun y i j =>
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e i),
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e j)⟫
      hg_smooth := hg_sm
      hg_symm := hg_symm
      hg_pos := hg_pos }
  obtain ⟨r_g, r_m, r_e, r_n, ρ_0, m_g, M_g, L_g,
    hr_g, hr_m, hr_e, hr_n, hρ_0, hm_g, hM_g, hL_g,
    hrm_lt, hrn_re, hre_rm, hrm_rg, hmbd, hmlip, hrg, _, hball_exp, hball_log⟩ :=
    M.exists_normal_package hn
  have hinner_M : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫ := hinner_eq
  have hlog_diag : ∀ p ∈ ball M.a₀ r_n, M.log p p = 0 := fun p hp => by
    have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball ((hrn_re.trans hre_rm).trans hrm_rg) hp
    have h1 := (hball_exp p hp 0 (by simpa [M.gnorm_zero] using hρ_0)).2.2.2.1
    have h0 : M.exp p 0 = p := by
      have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
      have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
      have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
        ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
      simpa [M.γExt_zero] using hhom
    rwa [h0] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ε : ℝ := min (1 / 2) (m_g ^ 2 / (32 * (M_g ^ 2 + 1) * (n : ℝ)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : ε ≤ m_g ^ 2 / (32 * (M_g ^ 2 + 1) * (n : ℝ)) := min_le_right _ _
  have hlo := (hasStrictFDerivAt_iff_isLittleO.mp M.log_hasStrictFDerivAt_diag).bound hε_pos
  obtain ⟨r_s, hr_s, hrs_sub⟩ := Metric.mem_nhds_iff.mp hlo
  let ρ : ℝ := min (min r_n r_s) (m_g ^ 2 / (32 * (L_g + 1)))
  have hρ_pos : 0 < ρ := lt_min (lt_min hr_n hr_s) (by positivity)
  have hρ_rn : ρ ≤ r_n := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_rs : ρ ≤ r_s := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Lg : 16 * L_g * ρ ≤ m_g ^ 2 / 2 := by
    have h1 : ρ ≤ m_g ^ 2 / (32 * (L_g + 1)) := min_le_right _ _
    have h2 : 0 < L_g + 1 := by linarith
    calc 16 * L_g * ρ ≤ 16 * (L_g + 1) * (m_g ^ 2 / (32 * (L_g + 1))) :=
          mul_le_mul (by linarith) h1 hρ_pos.le (by positivity)
      _ = m_g ^ 2 / 2 := by field_simp [h2.ne']; ring
  have hρ_rm : ρ ≤ r_m := hρ_rn.trans (hrn_re.trans hre_rm)
  have hlog_approx : ∀ p₁ ∈ ball M.a₀ ρ, ∀ p₂ ∈ ball M.a₀ ρ, ∀ q₁ ∈ ball M.a₀ ρ, ∀ q₂ ∈ ball M.a₀ ρ,
      ‖(M.log p₁ q₁ - M.log p₂ q₂) - ((q₁ - p₁) - (q₂ - p₂))‖ ≤ ε * max ‖p₁ - p₂‖ ‖q₁ - q₂‖ := by
    intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂
    have hmem : ((p₁, q₁), (p₂, q₂)) ∈ ball ((M.a₀, M.a₀), (M.a₀, M.a₀)) r_s := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (max_lt (Metric.ball_subset_ball hρ_rs hp₁) (Metric.ball_subset_ball hρ_rs hq₁))
        (max_lt (Metric.ball_subset_ball hρ_rs hp₂) (Metric.ball_subset_ball hρ_rs hq₂))
    have h1 := hrs_sub hmem
    simpa [Prod.norm_def, sub_sub_sub_comm] using h1
  have hlog_bd : ∀ p ∈ ball M.a₀ ρ, ∀ q ∈ ball M.a₀ ρ, ‖M.log p q‖ ≤ 2 * ‖q - p‖ := by
    intro p hp q hq
    have h1 := hlog_approx p hp p hp q hq p hp
    rw [hlog_diag p (Metric.ball_subset_ball hρ_rn hp), sub_zero, sub_self, sub_zero,
      norm_zero, max_eq_right (norm_nonneg _)] at h1
    have htri : ‖M.log p q‖ ≤ ‖M.log p q - (q - p)‖ + ‖q - p‖ := by
      simpa using norm_add_le (M.log p q - (q - p)) (q - p)
    linarith [mul_le_mul_of_nonneg_right hε_half (norm_nonneg (q - p)), norm_nonneg (q - p)]
  have hinner_ub : ∀ y ∈ ball M.a₀ ρ, ∀ u v : Euc n, |M.inner y u v| ≤ M_g ^ 2 * ‖u‖ * ‖v‖ := by
    intro y hy u v
    have hy_rm : y ∈ closedBall M.a₀ r_m := Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_rm hy)
    have hy_r1 : y ∈ ball M.a₀ M.r₁ := Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le) hy
    calc |M.inner y u v| ≤ M.gnorm y u * M.gnorm y v := M.inner_le_gnorm_mul hy_r1 u v
      _ ≤ (M_g * ‖u‖) * (M_g * ‖v‖) :=
          mul_le_mul (hmbd y hy_rm u).2 (hmbd y hy_rm v).2 (M.gnorm_nonneg _ _) (mul_nonneg hM_g.le (norm_nonneg _))
      _ = M_g ^ 2 * ‖u‖ * ‖v‖ := by ring
  have hinner_lb : ∀ y ∈ ball M.a₀ ρ, ∀ u : Euc n, m_g ^ 2 * ‖u‖ ^ 2 ≤ M.inner y u u := by
    intro y hy u
    have hy_rm : y ∈ closedBall M.a₀ r_m := Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_rm hy)
    have hy_r1 : y ∈ ball M.a₀ M.r₁ := Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le) hy
    have h1 := pow_le_pow_left₀ (mul_nonneg hm_g.le (norm_nonneg u)) (hmbd y hy_rm u).1 2
    rwa [mul_pow, M.gnorm_sq hy_r1] at h1
  let c₀ : ℝ := m_g ^ 2 / (32 * M_g ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hstrong_conv : ∀ x ∈ ball M.a₀ ρ, ∀ y ∈ ball M.a₀ ρ, ∀ z ∈ ball M.a₀ ρ,
      let m := (1 / 2 : ℝ) • (x + y)
      dist (φ.symm m) (φ.symm z) ^ 2 ≤
        (dist (φ.symm x) (φ.symm z) ^ 2 + dist (φ.symm y) (φ.symm z) ^ 2) / 2 -
          c₀ * dist (φ.symm x) (φ.symm y) ^ 2 := by
    intro x hx y hy z hz m
    have hm_ball : m ∈ ball M.a₀ ρ := by
      have h1 : m = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by simp [m, smul_add]
      rw [h1]
      exact (convex_ball M.a₀ ρ) hx hy (by norm_num) (by norm_num) (by norm_num)
    let h : Euc n := y - x
    have hseg : ∀ s ∈ Icc (0 : ℝ) (1 / 2), m + s • h ∈ ball M.a₀ ρ ∧ m - s • h ∈ ball M.a₀ ρ := by
      intro s hs
      have h1 : m + s • h = (1 / 2 - s) • x + (1 / 2 + s) • y := by
        simp only [m, h, smul_add, smul_sub, sub_smul, add_smul]; abel
      have h2 : m - s • h = (1 / 2 + s) • x + (1 / 2 - s) • y := by
        simp only [m, h, smul_add, smul_sub, sub_smul, add_smul]; abel
      exact ⟨h1 ▸ (convex_ball M.a₀ ρ) hx hy (by linarith [hs.2]) (by linarith [hs.1]) (by ring),
             h2 ▸ (convex_ball M.a₀ ρ) hx hy (by linarith [hs.1]) (by linarith [hs.2]) (by ring)⟩
    let g : ℝ → ℝ := fun s => dist (φ.symm (m + s • h)) (φ.symm z) ^ 2 +
      dist (φ.symm (m - s • h)) (φ.symm z) ^ 2
    let g' : ℝ → ℝ := fun s => 2 * (M.inner (m - s • h) (M.log (m - s • h) z) h -
      M.inner (m + s • h) (M.log (m + s • h) z) h)
    have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt g (g' s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have h1 := sq_dist_hasDerivAt_line hn x₀ M rfl hr₁_tgt hinner_M
        hr_g hr_m hr_e hr_n hρ_0 hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log
        (Metric.ball_subset_ball hρ_rn hz) (Metric.ball_subset_ball hρ_rn (hseg s hs).1) (x := m) (h := h) (t := s)
      have h2 := sq_dist_hasDerivAt_line hn x₀ M rfl hr₁_tgt hinner_M
        hr_g hr_m hr_e hr_n hρ_0 hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log
        (Metric.ball_subset_ball hρ_rn hz)
        (by simpa [sub_eq_add_neg, smul_neg] using Metric.ball_subset_ball hρ_rn (hseg s hs).2)
        (x := m) (h := -h) (t := s)
      have h2' : HasDerivAt (fun s => dist (φ.symm (m - s • h)) (φ.symm z) ^ 2)
          (2 * M.inner (m - s • h) (M.log (m - s • h) z) h) s := by
        have heq : (fun s : ℝ => dist (φ.symm (m + s • (-h))) (φ.symm z) ^ 2) =
            fun s => dist (φ.symm (m - s • h)) (φ.symm z) ^ 2 := by
          ext u; simp [sub_eq_add_neg, smul_neg]
        rw [heq] at h2
        refine h2.congr_deriv ?_
        simp only [sub_eq_add_neg, smul_neg, M.inner_neg_right]; ring
      exact (h1.add h2').congr_deriv (by dsimp [g']; ring)
    have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      have hterm : ∀ (sgn : ℝ) (hball_s : ∀ s ∈ Icc (0 : ℝ) (1 / 2), m + s • (sgn • h) ∈ ball M.a₀ ρ),
          ContinuousOn (fun s : ℝ => M.inner (m + s • (sgn • h)) (M.log (m + s • (sgn • h)) z) h) (Icc (0 : ℝ) (1 / 2)) := by
        intro sgn hball_s
        refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
        have hline_c : Continuous (fun s : ℝ => m + s • (sgn • h)) := continuous_const.add (continuous_id.smul continuous_const)
        have hg_c : ContinuousOn (fun s : ℝ => M.g (m + s • (sgn • h)) i j) (Icc (0 : ℝ) (1 / 2)) :=
          (M.hg_smooth i j).continuousOn.comp hline_c.continuousOn fun s hs =>
            Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le) (hball_s s hs)
        have hlog_c : ContinuousOn (fun s : ℝ => M.log (m + s • (sgn • h)) z) (Icc (0 : ℝ) (1 / 2)) := fun s hs => by
          have htgt_sz := (hball_log (m + s • (sgn • h)) (Metric.ball_subset_ball hρ_rn (hball_s s hs)) z
            (Metric.ball_subset_ball hρ_rn hz)).1
          have h1 : ContinuousAt (fun u : ℝ => M.log (m + u • (sgn • h)) z) s :=
            continuous_snd.continuousAt.comp
              (ContinuousAt.comp (g := M.EHomeo.symm) (f := fun u : ℝ => (m + u • (sgn • h), z))
                (M.EHomeo.continuousAt_symm htgt_sz) (hline_c.continuousAt.prodMk continuousAt_const))
          exact h1.continuousWithinAt
        exact (hg_c.mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hlog_c)).mul continuousOn_const
      have h1 := hterm (-1) fun s hs => by simpa [sub_eq_add_neg, smul_neg] using (hseg s hs).2
      have h2 := hterm 1 fun s hs => by simpa using (hseg s hs).1
      have h1' : ContinuousOn (fun s : ℝ => M.inner (m - s • h) (M.log (m - s • h) z) h) (Icc (0 : ℝ) (1 / 2)) := by
        have heq : (fun s : ℝ => M.inner (m + s • ((-1 : ℝ) • h)) (M.log (m + s • ((-1 : ℝ) • h)) z) h) =
            fun s : ℝ => M.inner (m - s • h) (M.log (m - s • h) z) h := by
          ext u; simp [sub_eq_add_neg, smul_neg]
        rwa [heq] at h1
      have h2' : ContinuousOn (fun s : ℝ => M.inner (m + s • h) (M.log (m + s • h) z) h) (Icc (0 : ℝ) (1 / 2)) := by
        have heq : (fun s : ℝ => M.inner (m + s • ((1 : ℝ) • h)) (M.log (m + s • ((1 : ℝ) • h)) z) h) =
            fun s : ℝ => M.inner (m + s • h) (M.log (m + s • h) z) h := by
          ext u; simp
        rwa [heq] at h2
      exact continuousOn_const.mul (h1'.sub h2')
    have hg'_lb : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 2 * m_g ^ 2 * s * ‖h‖ ^ 2 ≤ g' s := by
      intro s hs
      set p₁ : Euc n := m + s • h
      set p₂ : Euc n := m - s • h
      have hp₁ : p₁ ∈ ball M.a₀ ρ := (hseg s hs).1
      have hp₂ : p₂ ∈ ball M.a₀ ρ := (hseg s hs).2
      have hdiff_p : p₁ - p₂ = (2 * s) • h := by
        simp only [p₁, p₂, two_mul, add_smul]; abel
      have hnorm_dp : ‖p₁ - p₂‖ = 2 * s * ‖h‖ := by
        rw [hdiff_p, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      have hlog_err : ‖(M.log p₂ z - M.log p₁ z) - (p₁ - p₂)‖ ≤ ε * (2 * s * ‖h‖) := by
        have h1 := hlog_approx p₂ hp₂ p₁ hp₁ z hz z hz
        rw [sub_self, norm_zero, max_eq_left (norm_nonneg _), norm_sub_rev p₂ p₁, hnorm_dp] at h1
        have heq : (z - p₂) - (z - p₁) = p₁ - p₂ := by abel
        rwa [heq] at h1
      have hlog1_bd : ‖M.log p₁ z‖ ≤ 4 * ρ := by
        have h1 := hlog_bd p₁ hp₁ z hz
        have h2 : ‖z - p₁‖ ≤ 2 * ρ := by
          have hd1 : dist z M.a₀ < ρ := hz
          have hd2 : dist p₁ M.a₀ < ρ := hp₁
          have htri := dist_triangle z M.a₀ p₁
          rw [dist_comm M.a₀ p₁, dist_eq_norm] at htri
          linarith
        linarith
      have hsplit : g' s = 2 * M.inner p₂ ((2 * s) • h) h +
          2 * M.inner p₂ ((M.log p₂ z - M.log p₁ z) - (p₁ - p₂)) h +
          2 * (M.inner p₂ (M.log p₁ z) h - M.inner p₁ (M.log p₁ z) h) := by
        have h1 : M.inner p₂ ((M.log p₂ z - M.log p₁ z) - (p₁ - p₂)) h =
            M.inner p₂ (M.log p₂ z) h - M.inner p₂ (M.log p₁ z) h - M.inner p₂ (p₁ - p₂) h := by
          rw [M.inner_sub_left, M.inner_sub_left]
        rw [h1, hdiff_p]; dsimp [g', p₁, p₂]; ring
      rw [hsplit, M.inner_smul_left]
      have hs0 : 0 ≤ s := hs.1
      have hmain : 4 * m_g ^ 2 * s * ‖h‖ ^ 2 ≤ 2 * (2 * s * M.inner p₂ h h) := by
        have h1 := hinner_lb p₂ hp₂ h
        nlinarith
      have herr1 : |2 * M.inner p₂ ((M.log p₂ z - M.log p₁ z) - (p₁ - p₂)) h| ≤
          4 * M_g ^ 2 * ε * s * ‖h‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |M.inner p₂ ((M.log p₂ z - M.log p₁ z) - (p₁ - p₂)) h|
            ≤ 2 * (M_g ^ 2 * ‖(M.log p₂ z - M.log p₁ z) - (p₁ - p₂)‖ * ‖h‖) := by
              gcongr; exact hinner_ub p₂ hp₂ _ _
          _ ≤ 2 * (M_g ^ 2 * (ε * (2 * s * ‖h‖)) * ‖h‖) := by
              gcongr
          _ = 4 * M_g ^ 2 * ε * s * ‖h‖ ^ 2 := by ring
      have herr2 : |2 * (M.inner p₂ (M.log p₁ z) h - M.inner p₁ (M.log p₁ z) h)| ≤
          16 * L_g * ρ * s * ‖h‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hp₂_rm : p₂ ∈ closedBall M.a₀ r_m := Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_rm hp₂)
        have hp₁_rm : p₁ ∈ closedBall M.a₀ r_m := Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_rm hp₁)
        calc 2 * |M.inner p₂ (M.log p₁ z) h - M.inner p₁ (M.log p₁ z) h|
            ≤ 2 * (L_g * ‖p₂ - p₁‖ * ‖M.log p₁ z‖ * ‖h‖) := by
              gcongr; exact hmlip p₂ hp₂_rm p₁ hp₁_rm _ _
          _ ≤ 2 * (L_g * (2 * s * ‖h‖) * (4 * ρ) * ‖h‖) := by
              rw [norm_sub_rev p₂ p₁, hnorm_dp]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog1_bd (by positivity))
                  (norm_nonneg _))
                (by norm_num)
          _ = 16 * L_g * ρ * s * ‖h‖ ^ 2 := by ring
      have h4Mg_eps : 4 * M_g ^ 2 * ε ≤ m_g ^ 2 / 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 : 0 < (M_g ^ 2 + 1) * (n : ℝ) := by positivity
        calc 4 * M_g ^ 2 * ε
            ≤ 4 * ((M_g ^ 2 + 1) * (n : ℝ)) * (m_g ^ 2 / (32 * (M_g ^ 2 + 1) * (n : ℝ))) := by
              refine mul_le_mul ?_ hε_small hε_pos.le (by positivity)
              nlinarith [sq_nonneg M_g]
          _ = m_g ^ 2 / 8 := by field_simp [h2.ne']; ring
          _ ≤ m_g ^ 2 / 2 := by linarith [sq_nonneg m_g]
      have he1_neg : -(4 * M_g ^ 2 * ε * s * ‖h‖ ^ 2) ≤ 2 * M.inner p₂ ((M.log p₂ z - M.log p₁ z) - (p₁ - p₂)) h :=
        neg_le_of_abs_le herr1
      have he2_neg : -(16 * L_g * ρ * s * ‖h‖ ^ 2) ≤ 2 * (M.inner p₂ (M.log p₁ z) h - M.inner p₁ (M.log p₁ z) h) :=
        neg_le_of_abs_le herr2
      have hcomb_err : 4 * M_g ^ 2 * ε * s * ‖h‖ ^ 2 + 16 * L_g * ρ * s * ‖h‖ ^ 2 ≤ m_g ^ 2 * s * ‖h‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (by linarith : 4 * M_g ^ 2 * ε + 16 * L_g * ρ ≤ m_g ^ 2)
          (mul_nonneg hs0 (sq_nonneg ‖h‖))
        linarith
      have hnn : 0 ≤ m_g ^ 2 * s * ‖h‖ ^ 2 := by positivity
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_cont.intervalIntegrable
    have hmono : ∫ s in (0 : ℝ)..(1 / 2), 2 * m_g ^ 2 * s * ‖h‖ ^ 2 ≤ ∫ s in (0 : ℝ)..(1 / 2), g' s := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ hg'_cont.intervalIntegrable hg'_lb
      exact ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _
    have hlhs_val : ∫ s in (0 : ℝ)..(1 / 2), 2 * m_g ^ 2 * s * ‖h‖ ^ 2 = (m_g ^ 2 / 4) * ‖h‖ ^ 2 := by
      have heq : (fun s : ℝ => 2 * m_g ^ 2 * s * ‖h‖ ^ 2) = fun s => (2 * m_g ^ 2 * ‖h‖ ^ 2) * s := by
        ext s; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      ring
    have hg_diff : g (1 / 2) - g 0 =
        dist (φ.symm y) (φ.symm z) ^ 2 + dist (φ.symm x) (φ.symm z) ^ 2 - 2 * dist (φ.symm m) (φ.symm z) ^ 2 := by
      have hp1 : m + (1 / 2 : ℝ) • h = y := by
        simp only [m, h, smul_add, smul_sub]; ext i; simp; ring
      have hp2 : m - (1 / 2 : ℝ) • h = x := by
        simp only [m, h, smul_add, smul_sub]; ext i; simp; ring
      simp only [g, hp1, hp2, zero_smul, add_zero, sub_zero]; ring
    have hdist_xy : dist (φ.symm x) (φ.symm y) ≤ 2 * M_g * ‖h‖ := by
      rw [dist_eq_gnorm_log hn x₀ M rfl hr₁_tgt hinner_M hr_g hr_m hr_e hr_n hρ_0
        hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log
        (Metric.ball_subset_ball hρ_rn hx) (Metric.ball_subset_ball hρ_rn hy)]
      have hx_rm : x ∈ closedBall M.a₀ r_m := Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ_rm hx)
      calc M.gnorm x (M.log x y) ≤ M_g * ‖M.log x y‖ := (hmbd x hx_rm _).2
        _ ≤ M_g * (2 * ‖y - x‖) := mul_le_mul_of_nonneg_left (hlog_bd x hx y hy) hM_g.le
        _ = 2 * M_g * ‖h‖ := by ring
    have hdist_sq : c₀ * dist (φ.symm x) (φ.symm y) ^ 2 ≤ (m_g ^ 2 / 8) * ‖h‖ ^ 2 := by
      have hsq : dist (φ.symm x) (φ.symm y) ^ 2 ≤ (2 * M_g * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdist_xy 2
      calc c₀ * dist (φ.symm x) (φ.symm y) ^ 2
          ≤ c₀ * (2 * M_g * ‖h‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hc₀_pos.le
        _ = (m_g ^ 2 / 8) * ‖h‖ ^ 2 := by dsimp [c₀]; field_simp [hM_g.ne']; ring
    linarith
  let s : ℝ := ρ / 4
  have hs_pos : 0 < s := by dsimp [s]; linarith
  let a : Fin (n + 1) → Euc n := Fin.cases M.a₀ (fun j => M.a₀ + s • LocalMetric.e j)
  let p : Fin (n + 1) → X := fun i => φ.symm (a i)
  have ha_ball : ∀ i : Fin (n + 1), a i ∈ ball M.a₀ (ρ / 2) := fun i => by
    refine Fin.cases ?_ ?_ i
    · simpa [a] using mem_ball_self (x := M.a₀) (half_pos hρ_pos)
    · intro j
      simp only [a, Fin.cases_succ, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have he1 : ‖LocalMetric.e j‖ = 1 := by simp [LocalMetric.e]
      rw [he1, mul_one]; dsimp [s]; linarith
  let r_q : ℝ := min (ρ / 8) (s * m_g ^ 2 / (16 * (M_g ^ 2 + 1) * (n : ℝ)))
  have hr_q : 0 < r_q := lt_min (by linarith) (by positivity)
  have hball_ai_sub : ∀ i : Fin (n + 1), ball (a i) r_q ⊆ closedBall M.a₀ (3 * ρ / 4) := by
    intro i y hy
    show dist y M.a₀ ≤ 3 * ρ / 4
    have h1 : dist y (a i) < r_q := hy
    have h2 : r_q ≤ ρ / 4 := (min_le_left _ _).trans (by linarith)
    have h3 : dist (a i) M.a₀ < ρ / 2 := ha_ball i
    linarith [dist_triangle y (a i) M.a₀]
  have hcb_sub_ball : closedBall M.a₀ (3 * ρ / 4) ⊆ ball M.a₀ ρ :=
    Metric.closedBall_subset_ball (by linarith)
  have hball_ρ_tgt : ball M.a₀ ρ ⊆ φ.target :=
    (Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le)).trans hr₁_tgt
  have hopen_img : ∀ U : Set (Euc n), IsOpen U → U ⊆ ball M.a₀ ρ → IsOpen (φ.symm '' U) := by
    intro U hU hU_sub
    have hUtgt : U ⊆ φ.target := hU_sub.trans hball_ρ_tgt
    have heq : φ.symm '' U = φ.source ∩ φ ⁻¹' U := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨φ.map_target (hUtgt hy), by simpa [φ.right_inv (hUtgt hy)] using hy⟩
      · rintro ⟨hx, hφx⟩
        exact ⟨φ x, hφx, φ.left_inv hx⟩
    rw [heq]
    exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hU
  have hR_ex : ∀ i : Fin (n + 1), ∃ R > 0, closedBall (p i) (2 * R) ⊆ φ.symm '' ball (a i) r_q := by
    intro i
    have hU_open : IsOpen (φ.symm '' ball (a i) r_q) :=
      hopen_img (ball (a i) r_q) isOpen_ball ((hball_ai_sub i).trans hcb_sub_ball)
    have hpi_mem : p i ∈ φ.symm '' ball (a i) r_q := ⟨a i, mem_ball_self hr_q, rfl⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open (p i) hpi_mem
    refine ⟨r / 3, by linarith, (Metric.closedBall_subset_ball (by linarith : 2 * (r / 3) < r)).trans hr_sub⟩
  choose R hR_pos hR_sub using hR_ex
  let δ : ℝ := R 0
  have hδ_pos : 0 < δ := hR_pos 0
  refine ⟨n, p, R, fun _ => c₀, δ, hR_pos, fun _ => hc₀_pos, hδ_pos, ?_, ?_, ?_⟩
  ·
    intro i
    have hcomp_big : IsCompact (φ.symm '' closedBall M.a₀ (3 * ρ / 4)) :=
      (isCompact_closedBall M.a₀ (3 * ρ / 4)).image_of_continuousOn
        (φ.continuousOn_invFun.mono (hcb_sub_ball.trans hball_ρ_tgt))
    have hsub : closedBall (p i) (R i) ⊆ φ.symm '' closedBall M.a₀ (3 * ρ / 4) :=
      (Metric.closedBall_subset_closedBall (by linarith [hR_pos i] : R i ≤ 2 * R i)).trans
        ((hR_sub i).trans (Set.image_mono (hball_ai_sub i)))
    exact hcomp_big.of_isClosed_subset isClosed_closedBall hsub
  ·
    intro i x hx y hy
    have hsub_ρ : closedBall (p i) (R i) ⊆ φ.symm '' ball M.a₀ ρ :=
      (Metric.closedBall_subset_closedBall (by linarith [hR_pos i] : R i ≤ 2 * R i)).trans
        ((hR_sub i).trans (Set.image_mono ((hball_ai_sub i).trans hcb_sub_ball)))
    obtain ⟨x', hx', rfl⟩ := hsub_ρ hx
    obtain ⟨y', hy', rfl⟩ := hsub_ρ hy
    refine ⟨φ.symm ((1 / 2 : ℝ) • (x' + y')), fun z hz => ?_⟩
    obtain ⟨z', hz', rfl⟩ := hsub_ρ hz
    exact hstrong_conv x' hx' y' hy' z' hz'
  ·
    intro q hq x hx y hy hdist_eq
    have hq_coord : ∀ i : Fin (n + 1), ∃ q' ∈ ball (a i) r_q, φ.symm q' = q i := fun i =>
      hR_sub i (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) (hq i))
    choose q' hq'_ball hq'_eq using hq_coord
    have hq'_ρ : ∀ i : Fin (n + 1), q' i ∈ ball M.a₀ ρ := fun i =>
      hcb_sub_ball (hball_ai_sub i (hq'_ball i))
    have hball_q0 : ball (q 0) δ ⊆ φ.symm '' ball M.a₀ ρ := by
      intro w hw
      have hw_p0 : w ∈ closedBall (p 0) (2 * R 0) := by
        show dist w (p 0) ≤ 2 * R 0
        have h1 : dist w (q 0) < R 0 := hw
        have h2 : dist (q 0) (p 0) ≤ R 0 := hq 0
        linarith [dist_triangle w (q 0) (p 0)]
      exact Set.image_mono ((hball_ai_sub 0).trans hcb_sub_ball) (hR_sub 0 hw_p0)
    obtain ⟨x', hx', rfl⟩ := hball_q0 hx
    obtain ⟨y', hy', rfl⟩ := hball_q0 hy
    suffices hxy' : x' = y' by rw [hxy']
    let h : Euc n := y' - x'
    have hseg_xy : ∀ t ∈ Icc (0 : ℝ) 1, x' + t • h ∈ ball M.a₀ ρ := fun t ht => by
      have h1 : x' + t • h = (1 - t) • x' + t • y' := by
        simp only [h, smul_sub, sub_smul, one_smul]; abel
      rw [h1]
      exact (convex_ball M.a₀ ρ) hx' hy' (by linarith [ht.2]) ht.1 (by ring)
    have hint_j : ∀ j : Fin n,
        ∫ t in (0 : ℝ)..1,
          M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h = 0 := by
      intro j
      let ψ : ℝ → ℝ := fun t =>
        dist (φ.symm (x' + t • h)) (φ.symm (q' j.succ)) ^ 2 -
        dist (φ.symm (x' + t • h)) (φ.symm (q' 0)) ^ 2
      let ψ' : ℝ → ℝ := fun t =>
        (-2) * M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h
      have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1 := sq_dist_hasDerivAt_line hn x₀ M rfl hr₁_tgt hinner_M
          hr_g hr_m hr_e hr_n hρ_0 hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log
          (Metric.ball_subset_ball hρ_rn (hq'_ρ j.succ)) (Metric.ball_subset_ball hρ_rn (hseg_xy t ht))
          (x := x') (h := h) (t := t)
        have h2 := sq_dist_hasDerivAt_line hn x₀ M rfl hr₁_tgt hinner_M
          hr_g hr_m hr_e hr_n hρ_0 hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log
          (Metric.ball_subset_ball hρ_rn (hq'_ρ 0)) (Metric.ball_subset_ball hρ_rn (hseg_xy t ht))
          (x := x') (h := h) (t := t)
        exact (h1.sub h2).congr_deriv (by dsimp [ψ']; rw [M.inner_sub_left]; ring)
      have hψ'_cont : ContinuousOn ψ' (uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hterm : ∀ i : Fin (n + 1),
            ContinuousOn (fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' i)) h) (Icc (0 : ℝ) 1) := by
          intro i
          refine continuousOn_finsetSum _ fun a1 _ => continuousOn_finsetSum _ fun a2 _ => ?_
          have hline_c : Continuous (fun t : ℝ => x' + t • h) := continuous_const.add (continuous_id.smul continuous_const)
          have hg_c : ContinuousOn (fun t : ℝ => M.g (x' + t • h) a1 a2) (Icc (0 : ℝ) 1) :=
            (M.hg_smooth a1 a2).continuousOn.comp hline_c.continuousOn fun t ht =>
              Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le) (hseg_xy t ht)
          have hlog_c : ContinuousOn (fun t : ℝ => M.log (x' + t • h) (q' i)) (Icc (0 : ℝ) 1) := fun t ht => by
            have htgt_tq := (hball_log (x' + t • h) (Metric.ball_subset_ball hρ_rn (hseg_xy t ht))
              (q' i) (Metric.ball_subset_ball hρ_rn (hq'_ρ i))).1
            have hc1 : ContinuousAt (fun u : ℝ => M.log (x' + u • h) (q' i)) t :=
              continuous_snd.continuousAt.comp
                (ContinuousAt.comp (g := M.EHomeo.symm) (f := fun u : ℝ => (x' + u • h, q' i))
                  (M.EHomeo.continuousAt_symm htgt_tq) (hline_c.continuousAt.prodMk continuousAt_const))
            exact hc1.continuousWithinAt
          exact (hg_c.mul ((EuclideanSpace.proj a1).continuous.comp_continuousOn hlog_c)).mul continuousOn_const
        have heq : ψ' = fun t : ℝ => (-2) * (M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ)) h -
            M.inner (x' + t • h) (M.log (x' + t • h) (q' 0)) h) := by
          ext t; dsimp [ψ']; rw [M.inner_sub_left]
        rw [heq]
        exact continuousOn_const.mul ((hterm j.succ).sub (hterm 0))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_cont.intervalIntegrable
      have hψ10 : ψ 1 - ψ 0 = 0 := by
        have h1 : x' + (1 : ℝ) • h = y' := by simp [h]
        have h0 : x' + (0 : ℝ) • h = x' := by simp
        have heq_j : dist (φ.symm x') (q j.succ) = dist (φ.symm y') (q j.succ) := congrFun hdist_eq j.succ
        have heq_0 : dist (φ.symm x') (q 0) = dist (φ.symm y') (q 0) := congrFun hdist_eq 0
        simp only [ψ, h1, h0, hq'_eq, heq_j, heq_0, sub_self]
      rw [hψ10] at hftc
      have hmul : (-2 : ℝ) * ∫ t in (0 : ℝ)..1,
          M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h = 0 := by
        rw [← intervalIntegral.integral_const_mul]; exact hftc
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    let W : ℝ → Euc n := fun t =>
      ∑ j : Fin n, h.ofLp j • (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0))
    have hW_int_cont : ContinuousOn (fun t : ℝ => M.inner (x' + t • h) (W t) h) (Icc (0 : ℝ) 1) := by
      have hterm : ∀ j : Fin n,
          ContinuousOn (fun t : ℝ => h.ofLp j * M.inner (x' + t • h)
            (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h) (Icc (0 : ℝ) 1) := by
        intro j
        refine continuousOn_const.mul ?_
        have hinner_c : ∀ i : Fin (n + 1),
            ContinuousOn (fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' i)) h) (Icc (0 : ℝ) 1) := by
          intro i
          refine continuousOn_finsetSum _ fun a1 _ => continuousOn_finsetSum _ fun a2 _ => ?_
          have hline_c : Continuous (fun t : ℝ => x' + t • h) := continuous_const.add (continuous_id.smul continuous_const)
          have hg_c : ContinuousOn (fun t : ℝ => M.g (x' + t • h) a1 a2) (Icc (0 : ℝ) 1) :=
            (M.hg_smooth a1 a2).continuousOn.comp hline_c.continuousOn fun t ht =>
              Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le) (hseg_xy t ht)
          have hlog_c : ContinuousOn (fun t : ℝ => M.log (x' + t • h) (q' i)) (Icc (0 : ℝ) 1) := fun t ht => by
            have htgt_tq := (hball_log (x' + t • h) (Metric.ball_subset_ball hρ_rn (hseg_xy t ht))
              (q' i) (Metric.ball_subset_ball hρ_rn (hq'_ρ i))).1
            have hc1 : ContinuousAt (fun u : ℝ => M.log (x' + u • h) (q' i)) t :=
              continuous_snd.continuousAt.comp
                (ContinuousAt.comp (g := M.EHomeo.symm) (f := fun u : ℝ => (x' + u • h, q' i))
                  (M.EHomeo.continuousAt_symm htgt_tq) (hline_c.continuousAt.prodMk continuousAt_const))
            exact hc1.continuousWithinAt
          exact (hg_c.mul ((EuclideanSpace.proj a1).continuous.comp_continuousOn hlog_c)).mul continuousOn_const
        have heq : (fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h) =
            fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ)) h -
              M.inner (x' + t • h) (M.log (x' + t • h) (q' 0)) h := by
          ext t; rw [M.inner_sub_left]
        rw [heq]; exact (hinner_c j.succ).sub (hinner_c 0)
      have heq : (fun t : ℝ => M.inner (x' + t • h) (W t) h) =
          fun t : ℝ => ∑ j : Fin n, h.ofLp j * M.inner (x' + t • h)
            (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h := by
        ext t; simp only [W, M.inner_sum_left, M.inner_smul_left]
      rw [heq]
      exact continuousOn_finsetSum _ fun j _ => hterm j
    have hW_int_zero : ∫ t in (0 : ℝ)..1, M.inner (x' + t • h) (W t) h = 0 := by
      have heq : (fun t : ℝ => M.inner (x' + t • h) (W t) h) =
          fun t : ℝ => ∑ j : Fin n, h.ofLp j * M.inner (x' + t • h)
            (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h := by
        ext t; simp only [W, M.inner_sum_left, M.inner_smul_left]
      rw [heq, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, hint_j j, mul_zero]
      · intro j _
        have hinner_c : ∀ i : Fin (n + 1),
            ContinuousOn (fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' i)) h) (uIcc (0 : ℝ) 1) := by
          intro i; rw [Set.uIcc_of_le zero_le_one]
          refine continuousOn_finsetSum _ fun a1 _ => continuousOn_finsetSum _ fun a2 _ => ?_
          have hline_c : Continuous (fun t : ℝ => x' + t • h) := continuous_const.add (continuous_id.smul continuous_const)
          have hg_c : ContinuousOn (fun t : ℝ => M.g (x' + t • h) a1 a2) (Icc (0 : ℝ) 1) :=
            (M.hg_smooth a1 a2).continuousOn.comp hline_c.continuousOn fun t ht =>
              Metric.ball_subset_ball (hρ_rm.trans hrm_lt.le) (hseg_xy t ht)
          have hlog_c : ContinuousOn (fun t : ℝ => M.log (x' + t • h) (q' i)) (Icc (0 : ℝ) 1) := fun t ht => by
            have htgt_tq := (hball_log (x' + t • h) (Metric.ball_subset_ball hρ_rn (hseg_xy t ht))
              (q' i) (Metric.ball_subset_ball hρ_rn (hq'_ρ i))).1
            have hc1 : ContinuousAt (fun u : ℝ => M.log (x' + u • h) (q' i)) t :=
              continuous_snd.continuousAt.comp
                (ContinuousAt.comp (g := M.EHomeo.symm) (f := fun u : ℝ => (x' + u • h, q' i))
                  (M.EHomeo.continuousAt_symm htgt_tq) (hline_c.continuousAt.prodMk continuousAt_const))
            exact hc1.continuousWithinAt
          exact (hg_c.mul ((EuclideanSpace.proj a1).continuous.comp_continuousOn hlog_c)).mul continuousOn_const
        have hc : ContinuousOn (fun t : ℝ => h.ofLp j * M.inner (x' + t • h)
            (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h) (uIcc (0 : ℝ) 1) := by
          refine continuousOn_const.mul ?_
          have heq2 : (fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ) - M.log (x' + t • h) (q' 0)) h) =
              fun t : ℝ => M.inner (x' + t • h) (M.log (x' + t • h) (q' j.succ)) h -
                M.inner (x' + t • h) (M.log (x' + t • h) (q' 0)) h := by
            ext t; rw [M.inner_sub_left]
          rw [heq2]; exact (hinner_c j.succ).sub (hinner_c 0)
        exact hc.intervalIntegrable
    have hW_lb : ∀ t ∈ Icc (0 : ℝ) 1, (s * m_g ^ 2 / 2) * ‖h‖ ^ 2 ≤ M.inner (x' + t • h) (W t) h := by
      intro t ht
      set pt : Euc n := x' + t • h
      have hpt : pt ∈ ball M.a₀ ρ := hseg_xy t ht
      have hsh : s • h = ∑ j : Fin n, h.ofLp j • (s • LocalMetric.e j) := by
        ext m; simp [LocalMetric.e, Pi.single_apply]; ring
      have hW_err : ‖W t - s • h‖ ≤ (n : ℝ) * (2 * ε * s + 2 * r_q) * ‖h‖ := by
        have hsub_eq : W t - s • h =
            ∑ j : Fin n, h.ofLp j • ((M.log pt (q' j.succ) - M.log pt (q' 0)) - s • LocalMetric.e j) := by
          rw [hsh]; dsimp [W]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
        rw [hsub_eq]
        calc ‖∑ j : Fin n, h.ofLp j • ((M.log pt (q' j.succ) - M.log pt (q' 0)) - s • LocalMetric.e j)‖
            ≤ ∑ j : Fin n, ‖h.ofLp j • ((M.log pt (q' j.succ) - M.log pt (q' 0)) - s • LocalMetric.e j)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, (2 * ε * s + 2 * r_q) * ‖h‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hhj : |h.ofLp j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
              have hqj_err : ‖(q' j.succ - q' 0) - s • LocalMetric.e j‖ ≤ 2 * r_q := by
                have heq : (q' j.succ - q' 0) - s • LocalMetric.e j =
                    (q' j.succ - a j.succ) - (q' 0 - a 0) := by
                  simp only [a, Fin.cases_zero, Fin.cases_succ]; abel
                rw [heq]
                have h1 : ‖q' j.succ - a j.succ‖ < r_q := by simpa [dist_eq_norm] using hq'_ball j.succ
                have h2 : ‖q' 0 - a 0‖ < r_q := by simpa [dist_eq_norm] using hq'_ball 0
                linarith [norm_sub_le (q' j.succ - a j.succ) (q' 0 - a 0)]
              have hqj_norm : ‖q' j.succ - q' 0‖ ≤ 2 * s := by
                have htri : ‖q' j.succ - q' 0‖ ≤ ‖(q' j.succ - q' 0) - s • LocalMetric.e j‖ + ‖s • LocalMetric.e j‖ := by
                  simpa using norm_add_le ((q' j.succ - q' 0) - s • LocalMetric.e j) (s • LocalMetric.e j)
                have hse : ‖s • LocalMetric.e j‖ = s := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]; simp [LocalMetric.e]
                have hrq_le : 2 * r_q ≤ s := by
                  have h1 : r_q ≤ ρ / 8 := min_le_left _ _
                  dsimp [s]; linarith
                linarith
              have hlog_err : ‖(M.log pt (q' j.succ) - M.log pt (q' 0)) - (q' j.succ - q' 0)‖ ≤ 2 * ε * s := by
                have h1 := hlog_approx pt hpt pt hpt (q' j.succ) (hq'_ρ j.succ) (q' 0) (hq'_ρ 0)
                rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h1
                have heq : (q' j.succ - pt) - (q' 0 - pt) = q' j.succ - q' 0 := by abel
                rw [heq] at h1
                calc ‖(M.log pt (q' j.succ) - M.log pt (q' 0)) - (q' j.succ - q' 0)‖
                    ≤ ε * ‖q' j.succ - q' 0‖ := h1
                  _ ≤ ε * (2 * s) := mul_le_mul_of_nonneg_left hqj_norm hε_pos.le
                  _ = 2 * ε * s := by ring
              have htot : ‖(M.log pt (q' j.succ) - M.log pt (q' 0)) - s • LocalMetric.e j‖ ≤ 2 * ε * s + 2 * r_q := by
                have hsplit : (M.log pt (q' j.succ) - M.log pt (q' 0)) - s • LocalMetric.e j =
                    ((M.log pt (q' j.succ) - M.log pt (q' 0)) - (q' j.succ - q' 0)) +
                    ((q' j.succ - q' 0) - s • LocalMetric.e j) := by abel
                rw [hsplit]
                exact (norm_add_le _ _).trans (add_le_add hlog_err hqj_err)
              calc |h.ofLp j| * ‖(M.log pt (q' j.succ) - M.log pt (q' 0)) - s • LocalMetric.e j‖
                  ≤ ‖h‖ * (2 * ε * s + 2 * r_q) :=
                    mul_le_mul hhj htot (norm_nonneg _) (norm_nonneg _)
                _ = (2 * ε * s + 2 * r_q) * ‖h‖ := mul_comm _ _
          _ = (n : ℝ) * (2 * ε * s + 2 * r_q) * ‖h‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsplit : M.inner pt (W t) h = s * M.inner pt h h + M.inner pt (W t - s • h) h := by
        have h1 : M.inner pt (W t - s • h) h = M.inner pt (W t) h - s * M.inner pt h h := by
          rw [M.inner_sub_left, M.inner_smul_left]
        linarith
      rw [hsplit]
      have hmain : s * m_g ^ 2 * ‖h‖ ^ 2 ≤ s * M.inner pt h h := by
        have h1 := hinner_lb pt hpt h
        nlinarith
      have herr : |M.inner pt (W t - s • h) h| ≤
          M_g ^ 2 * (n : ℝ) * (2 * ε * s + 2 * r_q) * ‖h‖ ^ 2 := by
        calc |M.inner pt (W t - s • h) h|
            ≤ M_g ^ 2 * ‖W t - s • h‖ * ‖h‖ := hinner_ub pt hpt _ _
          _ ≤ M_g ^ 2 * ((n : ℝ) * (2 * ε * s + 2 * r_q) * ‖h‖) * ‖h‖ := by gcongr
          _ = M_g ^ 2 * (n : ℝ) * (2 * ε * s + 2 * r_q) * ‖h‖ ^ 2 := by ring
      have hcoeff_small : M_g ^ 2 * (n : ℝ) * (2 * ε * s + 2 * r_q) ≤ s * m_g ^ 2 / 2 := by
        have hden_pos : 0 < (M_g ^ 2 + 1) * (n : ℝ) := by positivity
        have h1 : M_g ^ 2 * (n : ℝ) * (2 * ε * s) ≤ s * m_g ^ 2 / 4 := by
          calc M_g ^ 2 * (n : ℝ) * (2 * ε * s)
              ≤ (M_g ^ 2 + 1) * (n : ℝ) * (2 * (m_g ^ 2 / (32 * (M_g ^ 2 + 1) * (n : ℝ))) * s) := by
                refine mul_le_mul (by nlinarith) ?_ (by positivity) (by positivity)
                gcongr
            _ = s * m_g ^ 2 / 16 := by field_simp [hden_pos.ne']; ring
            _ ≤ s * m_g ^ 2 / 4 := by nlinarith [sq_nonneg m_g]
        have h2 : M_g ^ 2 * (n : ℝ) * (2 * r_q) ≤ s * m_g ^ 2 / 4 := by
          have hrq2 : r_q ≤ s * m_g ^ 2 / (16 * (M_g ^ 2 + 1) * (n : ℝ)) := min_le_right _ _
          calc M_g ^ 2 * (n : ℝ) * (2 * r_q)
              ≤ (M_g ^ 2 + 1) * (n : ℝ) * (2 * (s * m_g ^ 2 / (16 * (M_g ^ 2 + 1) * (n : ℝ)))) := by
                refine mul_le_mul (by nlinarith) ?_ (by positivity) (by positivity)
                gcongr
            _ = s * m_g ^ 2 / 8 := by field_simp [hden_pos.ne']; ring
            _ ≤ s * m_g ^ 2 / 4 := by nlinarith [sq_nonneg m_g]
        linarith
      have herr_neg : -(s * m_g ^ 2 / 2 * ‖h‖ ^ 2) ≤ M.inner pt (W t - s • h) h := by
        have h1 := neg_le_of_abs_le herr
        have h2 : M_g ^ 2 * (n : ℝ) * (2 * ε * s + 2 * r_q) * ‖h‖ ^ 2 ≤ (s * m_g ^ 2 / 2) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_small (sq_nonneg _)
        linarith
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      intervalIntegrable_const
      ((by rwa [Set.uIcc_of_le zero_le_one] : ContinuousOn _ (uIcc (0 : ℝ) 1)).intervalIntegrable) hW_lb
    rw [intervalIntegral.integral_const, sub_zero, one_smul, hW_int_zero] at hmono
    have hnh0 : ‖h‖ = 0 := by
      have hpos_c : 0 < s * m_g ^ 2 / 2 := by positivity
      have hsq0 : ‖h‖ ^ 2 ≤ 0 := by nlinarith
      have hsq_eq : ‖h‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq_eq
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnh0)).symm
end MainProof
end Hilbert5H1
end
end

section
open scoped Manifold ContDiff Bundle Topology ENNReal Classical
open Metric Set Filter
theorem geometry :
  ∀ (n : ℕ) (X : Type*) [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X],
    ∃ (k : ℕ) (p : Fin (k + 1) → X) (R c : Fin (k + 1) → ℝ) (δ : ℝ),
      (∀ i, 0 < R i) ∧ (∀ i, 0 < c i) ∧ 0 < δ ∧
      (∀ i, IsCompact (Metric.closedBall (p i) (R i))) ∧
      (∀ i, ∀ x ∈ Metric.closedBall (p i) (R i), ∀ y ∈ Metric.closedBall (p i) (R i),
        ∃ m : X, ∀ z ∈ Metric.closedBall (p i) (R i),
          (dist m z) ^ 2 ≤ ((dist x z) ^ 2 + (dist y z) ^ 2) / 2 - c i * (dist x y) ^ 2) ∧
      (∀ q : Fin (k + 1) → X, (∀ i, q i ∈ Metric.closedBall (p i) (R i)) →
        Set.InjOn (fun x : X ↦ fun i : Fin (k + 1) ↦ dist x (q i)) (Metric.ball (q 0) δ)) := by
  intro n X _ _ _ _ _ _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Hilbert5H1.h1_zero X
  · exact Hilbert5H1.h1_pos hn X
end

section
namespace Hilbert5H1
open Metric Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical
lemma extend_fixed {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X]
    (e : Equiv.Perm X) (he : Isometry (e : X → X))
    (x₀ : X) (hx₀ : x₀ ∈ closure (interior {x : X | e x = x})) :
    x₀ ∈ interior {x : X | e x = x} := by
  let φ := chartAt (Euc n) x₀
  obtain ⟨r₁, hr₁, hr₁_tgt, hg_sm, hg_symm, hinner_eq, hg_pos⟩ := pullback_metric_exists (n := n) x₀
  let M : LocalMetric n :=
    { a₀ := φ x₀
      r₁ := r₁
      hr₁ := hr₁
      g := fun y i j =>
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e i),
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e j)⟫
      hg_smooth := hg_sm
      hg_symm := hg_symm
      hg_pos := hg_pos }
  obtain ⟨r_g, r_m, r_e, r_n, ρ_0, m_g, M_g, L_g,
    hr_g, hr_m, hr_e, hr_n, hρ_0, hm_g, hM_g, hL_g,
    hrm_lt, hrn_re, hre_rm, hrm_rg, hmbd, hmlip, hrg, _, hball_exp, hball_log⟩ :=
    M.exists_normal_package hn
  have hinner_M : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫ := hinner_eq
  let V := φ.source ∩ φ ⁻¹' ball M.a₀ r_n
  have vOpen : IsOpen V := φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source isOpen_ball
  have xv : x₀ ∈ V := ⟨mem_chart_source _ _,mem_ball_self hr_n⟩
  let S := interior {x : X | e x = x}
  have xfix : e x₀ = x₀ :=
    (isClosed_eq he.continuous continuous_id).closure_subset_iff.mpr interior_subset hx₀
  obtain ⟨p,hpV,hpS⟩ := mem_closure_iff_nhds.mp hx₀ V (vOpen.mem_nhds xv)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [vOpen.mem_nhds xv, he.continuous.continuousAt.preimage_mem_nhds
    (vOpen.mem_nhds (show e x₀ ∈ V by rwa [xfix]))] with z hz hez
  let u := M.log (φ p) (φ z) - M.log (φ p) (φ (e z))
  have diff (h : Euc n) (q : X) (hq : q ∈ V) :
      HasDerivAt (fun t : ℝ => dist (φ.symm (φ p + t • h)) q ^ 2)
        (-2 * M.inner (φ p) (M.log (φ p) (φ q)) h) 0 := by
    have d := sq_dist_hasDerivAt_line hn x₀ M rfl hr₁_tgt hinner_M hr_g hr_m hr_e hr_n hρ_0
      hrm_lt hrn_re hre_rm hrm_rg hm_g hmbd hrg hball_exp hball_log
      (q := φ q) (x := φ p) (h := h) (t := 0) hq.2 (by simpa using hpV.2)
    have inv : (chartAt (Euc n) x₀).symm (φ q) = q := φ.left_inv hq.1
    simpa only [zero_smul,add_zero,inv] using d
  have near : ∀ᶠ t : ℝ in 𝓝 0, φ.symm (φ p + t • u) ∈ S := by
    have co : ContinuousAt (fun t : ℝ => φ.symm (φ p + t • u)) 0 := by
      apply ContinuousAt.comp
      · apply φ.continuousAt_symm
        simpa using φ.map_source hpV.1
      · fun_prop
    apply co.preimage_mem_nhds
    simpa only [zero_smul,add_zero,φ.left_inv hpV.1] using isOpen_interior.mem_nhds hpS
  have equal : (fun t : ℝ => dist (φ.symm (φ p + t • u)) z ^ 2) =ᶠ[𝓝 0]
      (fun t : ℝ => dist (φ.symm (φ p + t • u)) (e z) ^ 2) := by
    filter_upwards [near] with t ht
    have hfix : e (φ.symm (φ p + t • u)) = φ.symm (φ p + t • u) := interior_subset (s := {x : X | e x = x}) ht
    simpa only [hfix] using congrArg (fun r : ℝ => r ^ 2) (he.dist_eq (φ.symm (φ p + t • u)) z).symm
  have grad := ((diff u z hz).congr_of_eventuallyEq equal.symm).unique (diff u (e z) hez)
  have inner0 : M.inner (φ p) u u = 0 := by
    change M.inner _ (M.log _ _ - M.log _ _) u = 0
    rw [M.inner_sub_left]
    linarith
  have uz : u = 0 := by
    by_contra h
    exact (M.inner_pos (Metric.ball_subset_ball ((hrn_re.trans hre_rm).trans hrm_lt.le) hpV.2) h).ne' inner0
  have logs := sub_eq_zero.mp uz
  have charts := congrArg (M.exp (φ p)) logs
  rw [(hball_log _ hpV.2 _ hz.2).2.2.2.1, (hball_log _ hpV.2 _ hez.2).2.2.2.1] at charts
  exact φ.injOn hez.1 hz.1 charts.symm
end Hilbert5H1
end

section
open scoped Manifold ContDiff Bundle Topology ENNReal Classical
open Metric Set Filter
open Hilbert5H1
theorem continuation :
  ∀ (n : ℕ) (X : Type*) [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) X],
    ∀ e : Equiv.Perm X, Isometry (e : X → X) →
      (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, e x = x) → e = 1 := by
  intro n X _ _ _ _ _ _ _ e he ⟨U, hU_open, hU_ne, hU_fix⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·
    obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
    have hsub : ∀ x : X, x = x₀ := by
      have hopen : IsOpen ({x₀} : Set X) := by
        have heq : (chartAt (Euc 0) x₀).source = {x₀} := by
          ext x; constructor
          · intro hx
            have h1 : chartAt (Euc 0) x₀ x = chartAt (Euc 0) x₀ x₀ := Subsingleton.elim _ _
            exact (chartAt (Euc 0) x₀).injOn hx (mem_chart_source (Euc 0) x₀) h1
          · rintro rfl; exact mem_chart_source (Euc 0) _
        rw [← heq]; exact (chartAt (Euc 0) x₀).open_source
      have huniv : ({x₀} : Set X) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ ⟨x₀, rfl⟩
      intro x
      have hx : x ∈ ({x₀} : Set X) := by rw [huniv]; trivial
      exact hx
    ext x
    exact (hsub (e x)).trans (hsub x).symm
  let S : Set X := interior {x : X | e x = x}
  have hS_ne : S.Nonempty := hU_ne.mono (interior_maximal hU_fix hU_open)
  have hS_clopen : IsClopen S :=
    ⟨closure_subset_iff_isClosed.mp fun x₀ hx₀ =>
      Hilbert5H1.extend_fixed hn e he x₀ hx₀, isOpen_interior⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ hS_ne
  ext x
  have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
  show e x = x
  exact interior_subset (s := {x : X | e x = x}) hx
end

section
open scoped Manifold ContDiff Bundle Topology ENNReal Classical
open Metric Set Filter
lemma edist_ne_top_of_connected {X : Type*} [EMetricSpace X] [ConnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ := by
  let S : Set X := {z | edist x z ≠ ⊤}
  have hopen : IsOpen S := by
    rw [EMetric.isOpen_iff]
    intro z hz
    refine ⟨1, zero_lt_one, fun w hw => ?_⟩
    have h1 : edist x w ≤ edist x z + edist z w := edist_triangle x z w
    have h2 : edist z w < 1 := by simpa [Metric.mem_eball, edist_comm] using hw
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hz, ne_top_of_lt h2⟩) h1
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, EMetric.isOpen_iff]
    intro z hz
    have hzt : edist x z = ⊤ := by simpa [S] using hz
    refine ⟨1, zero_lt_one, fun w hw => ?_⟩
    intro hwt
    have h1 : edist x z ≤ edist x w + edist w z := edist_triangle x w z
    have h2 : edist w z < 1 := by simpa [Metric.mem_eball] using hw
    exact (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hwt, ne_top_of_lt h2⟩) h1) hzt
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, by simp [S]⟩
  have hy : y ∈ S := by rw [huniv]; trivial
  exact hy
lemma fixed_center {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (iso : ∀ g : G, Isometry (g • · : X → X)) (p : X) (R : ℝ)
    (compact : IsCompact (Metric.closedBall p R))
    (bounded : ∀ g : G, dist p (g • p) ≤ R)
    (coef : ℝ) (positive : 0 < coef)
    (mid : ∀ x ∈ Metric.closedBall p R, ∀ y ∈ Metric.closedBall p R, ∃ m : X, ∀ g : G,
      (dist m (g • p)) ^ 2 ≤ ((dist x (g • p)) ^ 2 + (dist y (g • p)) ^ 2) / 2 -
        coef * (dist x y) ^ 2) :
    ∃ c ∈ Metric.closedBall p R, ∀ g : G, g • c = c := by
  let r (x : X) := ⨆ g : G, dist x (g • p)
  have rbd (x : X) : BddAbove (Set.range fun g : G => dist x (g • p)) := by
    refine ⟨dist x p + R, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (dist_triangle ..).trans (add_le_add_right (bounded g) _)
  have term (x : X) (g : G) : dist x (g • p) ≤ r x := le_ciSup (rbd x) g
  have distp (x : X) : dist x p ≤ r x := by simpa using term x 1
  have nonneg (x : X) : 0 ≤ r x := (dist_nonneg (x := x) (y := p)).trans (distp x)
  have triangle (x y : X) : r x ≤ dist x y + r y := by
    apply ciSup_le; intro g
    exact (dist_triangle ..).trans (add_le_add_right (term y g) _)
  have lips : LipschitzWith 1 r := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    have h := triangle x y; have k := triangle y x; rw [dist_comm y x] at k
    constructor <;> linarith
  have pR : r p ≤ R := ciSup_le bounded
  have pp : p ∈ Metric.closedBall p R := mem_closedBall.mpr (by simpa using bounded 1)
  obtain ⟨c, hc, opt⟩ := compact.exists_isMinOn ⟨p, pp⟩ lips.continuous.continuousOn
  have rmin : r c ≤ R := (opt pp).trans pR
  have global_min (x : X) : r c ≤ r x := by
    by_cases inball : x ∈ Metric.closedBall p R
    · exact opt inball
    · exact rmin.trans ((le_of_lt (lt_of_not_ge inball)).trans (distp x))
  have invle (g : G) (x : X) : r (g • x) ≤ r x := by
    apply ciSup_le; intro k
    have eq : k • p = g • ((g⁻¹ * k) • p) := by simp [mul_smul]
    rw [eq, (iso g).dist_eq]; exact term x _
  have uniq (y : X) (hy : r y = r c) : y = c := by
    have yb : y ∈ Metric.closedBall p R := mem_closedBall.mpr ((distp y).trans (hy ▸ rmin))
    obtain ⟨m, hm⟩ := mid c hc y yb
    let z := (r c) ^ 2 - coef * (dist c y) ^ 2
    have lim (g : G) : dist m (g • p) ^ 2 ≤ z := by
      have x := sq_le_sq' (by linarith [nonneg c, dist_nonneg (x := c) (y := g • p)]) (term c g)
      have y' := sq_le_sq' (by linarith [nonneg y, dist_nonneg (x := y) (y := g • p)]) (term y g)
      rw [hy] at y'
      dsimp [z]; linarith [hm g]
    have zz : 0 ≤ z := (sq_nonneg _).trans (lim 1)
    have rm : r m ≤ Real.sqrt z := ciSup_le fun g => Real.le_sqrt_of_sq_le (lim g)
    have minimal := mul_self_le_mul_self (nonneg c) ((global_min m).trans rm)
    have root := Real.sq_sqrt zz
    have d : dist c y = 0 := by
      by_contra ne
      have str := mul_pos positive (sq_pos_of_ne_zero ne)
      dsimp [z] at root str
      nlinarith
    exact (dist_eq_zero.mp d).symm
  exact ⟨c, hc, fun g => uniq _ (le_antisymm (invle g c) (global_min _))⟩
lemma determining_of_local_distances {X I : Type*} [MetricSpace X] (c : I → X) (i₀ : I)
    (δ : ℝ) (dp : 0 < δ)
    (coords : Set.InjOn (fun x : X => fun i : I => dist x (c i)) (Metric.ball (c i₀) δ))
    (extend_id : ∀ e : Equiv.Perm X, Isometry (e : X → X) →
      (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, e x = x) → e = 1)
    (e : Equiv.Perm X) (iso : Isometry (e : X → X)) (fixed : ∀ i, e (c i) = c i) : e = 1 := by
  apply extend_id e iso
  refine ⟨Metric.ball (c i₀) δ, isOpen_ball, ⟨c i₀, mem_ball_self dp⟩, ?_⟩
  intro x hx
  have invariant (i : I) : dist (e x) (c i) = dist x (c i) := by
    rw [← fixed i]; simpa only [fixed] using iso.dist_eq x (c i)
  exact coords (mem_ball.mpr ((invariant i₀).trans_lt (mem_ball.mp hx))) hx (funext invariant)
lemma local_nss {X I : Type*} [MetricSpace X] [Fintype I] (p : I → X)
    (R coef : I → ℝ) (pos : ∀ i, 0 < R i) (strong : ∀ i, 0 < coef i)
    (compact : ∀ i, IsCompact (Metric.closedBall (p i) (R i)))
    (mid : ∀ i, ∀ x ∈ Metric.closedBall (p i) (R i), ∀ y ∈ Metric.closedBall (p i) (R i),
      ∃ m : X, ∀ z ∈ Metric.closedBall (p i) (R i),
        (dist m z) ^ 2 ≤ ((dist x z) ^ 2 + (dist y z) ^ 2) / 2 - coef i * (dist x y) ^ 2)
    (det : ∀ c : I → X, (∀ i, c i ∈ Metric.closedBall (p i) (R i)) →
      ∀ e : Equiv.Perm X, Isometry (e : X → X) → (∀ i, e (c i) = c i) → e = 1) :
    ∃ U : Set (X → X), IsOpen U ∧ id ∈ U ∧
      ∀ K : Subgroup (Equiv.Perm X), (∀ e ∈ K, Isometry (e : X → X)) →
        (∀ e ∈ K, (e : X → X) ∈ U) → K = ⊥ := by
  let U : Set (X → X) := ⋂ i, (fun f : X → X => f (p i)) ⁻¹' Metric.ball (p i) (R i)
  have op : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_ball.preimage (continuous_apply (p i))
  refine ⟨U, op, mem_iInter.mpr fun i => mem_ball_self (pos i), ?_⟩
  intro K iso all
  have bounded (i : I) (e : K) : dist (p i) (e • p i) ≤ R i := by
    have v := mem_iInter.mp (all e.val e.property) i
    change dist (e • p i) (p i) < R i at v
    rw [dist_comm]; exact v.le
  have centers (i : I) : ∃ c ∈ Metric.closedBall (p i) (R i), ∀ e : K, e • c = c :=
    fixed_center (fun e => iso e.val e.property) (p i) (R i) (compact i) (bounded i)
      (coef i) (strong i) (by
        intro x hx y hy
        obtain ⟨m, hm⟩ := mid i x hx y hy
        exact ⟨m, fun e => hm (e • p i) (mem_closedBall.mpr (by rw [dist_comm]; exact bounded i e))⟩)
  choose c near fixed using centers
  apply le_antisymm _ bot_le
  intro e he
  exact Subgroup.mem_bot.mpr (det c near e (iso e he) fun i => fixed i (⟨e, he⟩ : K))
end

section
open scoped Manifold ContDiff Bundle Topology ENNReal Classical
open Metric Set Filter Hilbert5H1
theorem oma_root_main_Hilbert5_hilbert_smith_conjecture_variants_riemannian : type_of% @Hilbert5.hilbert_smith_conjecture.variants.riemannian := by
  intro G _ _ n X hEM hConn hCS hMan hRB hCRB hRM hTG hLC hAct hCSmul hFaith hiso
  let instMS : MetricSpace X := EMetricSpace.toMetricSpace (fun x y : X => edist_ne_top_of_connected x y)
  obtain ⟨k,p,R,c,δ,hR,hc,hδ,hcompact,hmid,hcoords⟩ := geometry n X
  have determines (q : Fin (k+1) → X) (hq : ∀ i, q i ∈ closedBall (p i) (R i)) :=
    determining_of_local_distances q 0 δ hδ (hcoords q hq) (continuation n X)
  obtain ⟨U,hu,hid,hkill⟩ := local_nss p R c hR hc hcompact hmid determines
  let ρ := MulAction.toPermHom G X
  let act (g : G) (x : X) := g • x
  have hcont : Continuous act := continuous_pi fun _ => continuous_id.smul continuous_const
  have hT2 : T2Space G := T2Space.of_injective_continuous (f := act)
    (fun _ _ h => eq_of_smul_eq_smul (congrFun h)) hcont
  apply AlmostConnected.Recognition.admits_of_noSmallSubgroups
  refine ⟨act ⁻¹' U, (hu.preimage hcont).mem_nhds ?_, ?_⟩
  · have eq : act (1:G) = id := funext (one_smul G)
    change act 1 ∈ U
    rwa [eq]
  intro K hk
  have zero : K.map ρ = ⊥ := hkill _ (by rintro _ ⟨g,_,rfl⟩; exact hiso g)
    (by rintro _ ⟨g,hg,rfl⟩; exact hk hg)
  apply le_antisymm _ bot_le
  intro g hg
  have mem : ρ g ∈ K.map ρ := ⟨g,hg,rfl⟩
  rw [zero] at mem
  apply MulAction.toPerm_injective (β := X)
  change ρ g = ρ 1
  simpa only [map_one] using Subgroup.mem_bot.mp mem
end

-- Step tail: the accepted root proves Gleason–Yamabe's no-small-subgroups theorem
-- `AlmostConnected.Recognition.admits_of_noSmallSubgroups (h : HSFormal.NoSmallSubgroups G) : AdmitsLieGroupStructure G`
-- for locally compact Hausdorff topological groups, where `HSFormal.NoSmallSubgroups G := ∃ W ∈ 𝓝 1,
-- ∀ S : Subgroup G, (S : Set G) ⊆ W → S = ⊥`. H3's hypothesis gives such a W (an open set containing 1).
theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1.H3 := by
  intro G _ _ _ _ _ hV
  obtain ⟨V, hVo, h1, hsub⟩ := hV
  exact AlmostConnected.Recognition.admits_of_noSmallSubgroups ⟨V, hVo.mem_nhds h1, hsub⟩
