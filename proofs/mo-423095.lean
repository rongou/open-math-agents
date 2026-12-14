import OMAStatements.S_mo_423095
/-
Crux. For every measurable S contained in a compact subset of Euclidean three-space,
every smooth p, r : ℝ³ → ℝ, every five sequences F, G, H, J, U of smooth real-valued
functions on ℝ³, every f ∈ L²(S), and every C ≥ 0, suppose that for all k ∈ ℕ and x ∈ S,
D₂ Fₖ(x) + D₀ Gₖ(x) − D₁ Hₖ(x) + p(x) (Gₖ(x) − Jₖ(x)) = r(x) Uₖ(x).
Suppose Fₖ − f, Gₖ, Hₖ, and Jₖ tend to zero in L²(S), and ∫ₛ Uₖ² ≤ C for all
sufficiently large k. Then for every smooth real-valued t on ℝ³ with compact
topological support contained in S, |∫ₛ f D₂ t| ≤ √C √(∫ₛ (r t)²).
-/

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology
open OMA.S_mo_423095

noncomputable section

private abbrev E := Coord 3
universe v

private abbrev Torus := ULift.{v} (Fin 3 → Real.Angle)

private local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def cut (c : Real.Angle) : ℝ := by
  classical
  exact if c = 0 then Real.pi else 0

private theorem cut_ne (c : Real.Angle) : (cut c : Real.Angle) ≠ c := by
  classical
  unfold cut
  split
  · rename_i h
    rw [h]
    intro he
    have hc := congrArg Real.Angle.cos he
    rw [Real.Angle.cos_coe_pi, Real.Angle.cos_zero] at hc
    norm_num at hc
  · rename_i h
    simpa using Ne.symm h

private def q (u : E) : Torus.{v} := ⟨fun i => (u i : Real.Angle)⟩

private theorem q_add (u v : E) : q (u + v) = (q u : Torus.{v}) + q v := by
  apply ULift.ext
  funext i
  exact AddCircle.coe_add (2 * Real.pi) (u i) (v i)

private theorem q_sub (u v : E) : q (u - v) = (q u : Torus.{v}) - q v := by
  apply ULift.ext
  funext i
  exact AddCircle.coe_sub (2 * Real.pi) (u i) (v i)

private def torusChart (c : Torus.{v}) : OpenPartialHomeomorph Torus.{v} E :=
  Homeomorph.ulift.transOpenPartialHomeomorph
    ((OpenPartialHomeomorph.pi fun i =>
      (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) (cut (c.down i))).symm).transHomeomorph
        (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm)

private theorem torusChart_symm (c : Torus.{v}) (u : E) : (torusChart c).symm u = q u := rfl

private theorem torusChart_target (c : Torus.{v}) (u : E) :
    u ∈ (torusChart c).target ↔ ∀ i, u i ∈ Ioo (cut (c.down i)) (cut (c.down i) + 2 * Real.pi) := by
  change (∀ i ∈ (univ : Set (Fin 3)), u i ∈ Ioo _ _) ↔ _
  simp

private theorem torusChart_source (c : Torus.{v}) (x : Torus.{v}) :
    x ∈ (torusChart c).source ↔ ∀ i, x.down i ≠ (cut (c.down i) : Real.Angle) := by
  change (∀ i ∈ (univ : Set (Fin 3)), x.down i ∈ ({(cut (c.down i) : Real.Angle)} : Set _ )ᶜ) ↔ _
  simp

private local instance torusCharted : ChartedSpace E Torus.{v} where
  atlas := range torusChart
  chartAt := torusChart
  mem_chart_source c := (torusChart_source c c).2 (fun i => (cut_ne (c.down i)).symm)
  chart_mem_atlas c := ⟨c, rfl⟩

private theorem eventually_torusChart (c : Torus.{v}) (u : E) (hu : q u ∈ (torusChart c).source) :
    (fun v => torusChart c (q v)) =ᶠ[𝓝 u] fun v => v + (torusChart c (q u) - u) := by
  let δ := torusChart c (q u) - u
  have hδ : (q δ : Torus.{v}) = 0 := by
    rw [show δ = _ from rfl, q_sub, ← torusChart_symm c, (torusChart c).left_inv hu, sub_self]
  have hmem : u + δ ∈ (torusChart c).target := by
    simpa [δ, add_sub_cancel] using (torusChart c).map_source hu
  have hc : Continuous (fun v : E => v + δ) := continuous_id.add continuous_const
  filter_upwards [(hc.continuousAt (x := u)).eventually_mem ((torusChart c).open_target.mem_nhds hmem)]
    with v hv
  calc
    torusChart c (q v) = torusChart c (q (v + δ)) := by rw [q_add, hδ, add_zero]
    _ = v + δ := (torusChart c).right_inv hv

private local instance torusManifold : IsManifold (𝓘(ℝ, E)) ∞ Torus.{v} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  intro u hu
  have hus : q u ∈ (torusChart b).source := hu.2
  have h := eventually_torusChart b u hus
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt

private theorem q_mem_chart (c : Torus.{v}) (u : E) (hu : u ∈ (torusChart c).target) :
    q u ∈ (torusChart c).source := (torusChart c).map_target hu

private theorem q_surjective : Function.Surjective (q : E → Torus.{v}) := by
  intro c
  exact ⟨torusChart c c, (torusChart c).left_inv (mem_chart_source E c)⟩

private local instance angleCompact : CompactSpace Real.Angle :=
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

private local instance torusSecondCountable : SecondCountableTopology Torus.{v} :=
  ChartedSpace.secondCountable_of_sigmaCompact E Torus.{v}

private theorem mfderiv_torusChart (c x : Torus.{v}) (hx : x ∈ (torusChart c).source) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart c) x = ContinuousLinearMap.id ℝ E := by
  change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E c) x = _
  rw [mfderiv_chartAt_eq_tangentCoordChange (x := x) (y := c) hx, tangentCoordChange_def]
  have hr : Set.range (𝓘(ℝ, E)) = univ := range_id
  rw [hr, fderivWithin_univ]
  let u := torusChart x x
  have hqu : q u = x := (torusChart x).left_inv (mem_chart_source E x)
  have h := eventually_torusChart c u (hqu ▸ hx)
  change fderiv ℝ (fun v => torusChart c (q v)) u = _
  rw [h.fderiv_eq, fderiv_add_const]
  exact fderiv_id

private theorem mfderiv_torusChart_symm (c : Torus.{v}) (u : E) (hu : u ∈ (torusChart c).target) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart c).symm u = ContinuousLinearMap.id ℝ E := by
  change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E c).symm u = _
  rw [MDifferentiableAt.mfderiv (mdifferentiableAt_atlas_symm (chart_mem_atlas E c) hu)]
  have hr : Set.range (𝓘(ℝ, E)) = univ := range_id
  rw [hr, fderivWithin_univ]
  change fderiv ℝ (fun v => torusChart (q u : Torus.{v}) (q v)) u = _
  have h := eventually_torusChart (q u : Torus.{v}) u (mem_chart_source E (q u))
  rw [h.fderiv_eq, fderiv_add_const]
  exact fderiv_id

private def lifted (A : OneForm 3 Torus.{v}) (i a : Fin 3) (u : E) : ℝ :=
  (show E from A (q u) (EuclideanSpace.single i 1)) a

private theorem formComponent_eq_lifted (A : OneForm 3 Torus.{v}) (c : Torus.{v}) (i a : Fin 3)
    {u : E} (hu : u ∈ (torusChart c).target) :
    formComponent A c i a u = lifted A i a u := by
  unfold formComponent coordVector
  change (show E from (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart c) ((torusChart c).symm u))
    (A ((torusChart c).symm u) ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart c).symm u)
      (EuclideanSpace.single i 1)))) a = _
  rw [mfderiv_torusChart_symm c u hu, mfderiv_torusChart c _ ((torusChart c).map_target hu)]
  rfl

private theorem smooth_iff_lifted (A : OneForm 3 Torus.{v}) :
    SmoothOneForm A ↔ ∀ i a, ContDiff ℝ ∞ (lifted A i a) := by
  constructor
  · intro hs i a
    apply contDiff_iff_contDiffAt.mpr
    intro u
    let c : Torus.{v} := q u
    let δ := torusChart c c - u
    have hδ : (q δ : Torus.{v}) = 0 := by
      change (q (torusChart c c - u) : Torus.{v}) = 0
      rw [q_sub, ← torusChart_symm c, (torusChart c).left_inv (mem_chart_source E c)]
      exact sub_self c
    have hu : u + δ ∈ (torusChart c).target := by
      simpa [δ, add_sub_cancel] using (torusChart c).map_source (mem_chart_source E c)
    have hsm : ContDiffAt ℝ ∞ (fun v => formComponent A c i a (v + δ)) u :=
      ((hs c i a).contDiffAt ((torusChart c).open_target.mem_nhds hu)).comp u
        (contDiff_id.add contDiff_const).contDiffAt
    apply hsm.congr_of_eventuallyEq
    have hc : Continuous (fun v : E => v + δ) := continuous_id.add continuous_const
    filter_upwards [(hc.continuousAt (x := u)).eventually_mem ((torusChart c).open_target.mem_nhds hu)]
      with v hv
    rw [formComponent_eq_lifted A c i a hv]
    have he : (q v : Torus.{v}) = q (v + δ) := by rw [q_add, hδ, add_zero]
    exact congrArg (fun z : Torus.{v} => (show E from A z (EuclideanSpace.single i 1)) a) he
  · intro hs c i a
    exact (hs i a).contDiffOn.congr (fun _ hu => formComponent_eq_lifted A c i a hu)

private theorem lifted_sub (A B : OneForm 3 Torus.{v}) (i a : Fin 3) :
    lifted (A - B) i a = lifted A i a - lifted B i a := by
  funext u
  rfl

private abbrev D := @coordDeriv 3

private theorem smooth_D {f : E → ℝ} {i : Fin 3} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (D i f) s := by
  apply ContDiffOn.congr (f := fun x => fderivWithin ℝ f s x (EuclideanSpace.single i 1))
  · apply ContDiffOn.clm_apply _ contDiffOn_const
    exact hf.fderivWithin hs.uniqueDiffOn (by simp)
  · intro x hx
    unfold D coordDeriv
    rw [fderivWithin_eq_fderiv (hs.uniqueDiffWithinAt hx)
      ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))]

private theorem D_comm {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    D i (D j f) x = D j (D i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D coordDeriv
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv,
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simpa using (hf.isSymmSndFDerivAt (by simpa [minSmoothness] using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤) : (2 : ℕ∞ω) ≤ ∞))).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private def xy (p a b c : E → ℝ) : E → ℝ :=
  fun x => D 0 c x - D 1 b x + p x * c x - p x * a x

private def yz (p a b c : E → ℝ) : E → ℝ :=
  fun x => D 1 c x - D 2 b x + p x * a x

private def xz (p b c : E → ℝ) : E → ℝ :=
  fun x => D 0 c x - D 2 b x + p x * c x

private def xzFirst (a b : E → ℝ) : E → ℝ :=
  fun x => D 0 b x - D 2 a x

private theorem curvature_identity
    {s : Set E} (hs : IsOpen s) {p a₀ a₂ b₀ b₁ b₂ : E → ℝ}
    (hp : ContDiffOn ℝ ∞ p s)
    (ha₀ : ContDiffOn ℝ ∞ a₀ s) (ha₂ : ContDiffOn ℝ ∞ a₂ s)
    (hb₀ : ContDiffOn ℝ ∞ b₀ s) (hb₁ : ContDiffOn ℝ ∞ b₁ s)
    (hb₂ : ContDiffOn ℝ ∞ b₂ s)
    {x : E} (hx : x ∈ s) (hp₁ : D 1 p x = 0) (hp₂ : D 2 p x = 0) :
    D 2 (xy p a₀ b₀ b₁) x + D 0 (yz p a₂ b₁ b₂) x -
        D 1 (xz p b₀ b₂) x + p x * (yz p a₂ b₁ b₂ x - xzFirst a₀ a₂ x) =
      (D 0 p x + p x ^ 2) * a₂ x := by
  have hd {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have hadd {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (i : Fin 3) :
      D i (fun y => f y + g y) x = D i f x + D i g x := by
    change D i (f + g) x = _
    simp [D, coordDeriv, fderiv_add (hd hf) (hd hg)]
  have hsub {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (i : Fin 3) :
      D i (fun y => f y - g y) x = D i f x - D i g x := by
    change D i (f - g) x = _
    simp [D, coordDeriv, fderiv_sub (hd hf) (hd hg)]
  have hmul {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (i : Fin 3) :
      D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
    change D i (f * g) x = _
    simp only [D, coordDeriv, fderiv_mul (hd hf) (hd hg)]
    simp [D, coordDeriv, mul_comm, add_comm]
  have hDb₀ i := smooth_D (i := i) hs hb₀
  have hDb₁ i := smooth_D (i := i) hs hb₁
  have hDb₂ i := smooth_D (i := i) hs hb₂
  unfold xy yz xz xzFirst
  rw [hsub (((hDb₁ 0).sub (hDb₀ 1)).add (hp.mul hb₁)) (hp.mul ha₀),
    hadd ((hDb₁ 0).sub (hDb₀ 1)) (hp.mul hb₁), hsub (hDb₁ 0) (hDb₀ 1),
    hadd ((hDb₂ 1).sub (hDb₁ 2)) (hp.mul ha₂), hsub (hDb₂ 1) (hDb₁ 2),
    hadd ((hDb₂ 0).sub (hDb₀ 2)) (hp.mul hb₂), hsub (hDb₂ 0) (hDb₀ 2),
    hmul hp ha₀, hmul hp hb₁, hmul hp ha₂, hmul hp hb₂, hp₁, hp₂,
    D_comm (hb₁.contDiffAt (hs.mem_nhds hx)) 2 0,
    D_comm (hb₀.contDiffAt (hs.mem_nhds hx)) 2 1,
    D_comm (hb₂.contDiffAt (hs.mem_nhds hx)) 0 1]
  ring


private abbrev proj (i : Fin 3) : E →L[ℝ] ℝ := PiLp.proj 2 _ i

private def warp (r : ℝ) : ℝ := 2 + Real.cos r

private theorem warp_lower (r : ℝ) : 1 ≤ warp r := by
  unfold warp
  linarith [Real.neg_one_le_cos r]

private theorem warp_upper (r : ℝ) : warp r ≤ 3 := by
  unfold warp
  linarith [Real.cos_le_one r]

private theorem warp_pos (r : ℝ) : 0 < warp r := lt_of_lt_of_le zero_lt_one (warp_lower r)

private def weight (u : E) (i : Fin 3) : ℝ := if i = 1 then warp (u 0) ^ 2 else 1

private def torusWeight (x : Torus.{v}) (i : Fin 3) : ℝ :=
  if i = 1 then (2 + Real.Angle.cos (x.down 0)) ^ 2 else 1

private theorem torusWeight_q (u : E) (i : Fin 3) : torusWeight (q u) i = weight u i := by
  simp [torusWeight, weight, q, warp, Real.Angle.cos_coe]

private theorem weight_lower (u : E) (i : Fin 3) : 1 ≤ weight u i := by
  classical
  unfold weight
  split
  · nlinarith [warp_lower (u 0), sq_nonneg (warp (u 0) - 1)]
  · exact le_rfl

private theorem weight_upper (u : E) (i : Fin 3) : weight u i ≤ 9 := by
  classical
  unfold weight
  split
  · nlinarith [warp_upper (u 0), warp_lower (u 0)]
  · norm_num

private theorem weight_pos (u : E) (i : Fin 3) : 0 < weight u i :=
  lt_of_lt_of_le zero_lt_one (weight_lower u i)

private theorem contDiff_weight (i : Fin 3) : ContDiff ℝ ∞ fun u => weight u i := by
  by_cases h : i = 1
  · simp only [weight, h, if_true, warp]
    fun_prop
  · simp [weight, h, contDiff_const]

private def metricInner (x : Torus.{v}) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i : Fin 3, (proj i).smulRight (torusWeight x i • proj i)

private theorem metricInner_apply (x : Torus.{v}) (u v : E) :
    metricInner x u v = ∑ i : Fin 3, torusWeight x i * u i * v i := by
  simp only [metricInner, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, PiLp.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem metricMatrix_eq_diag (c : Torus.{v}) (u : E) (hu : u ∈ (torusChart c).target) :
    metricMatrix (n := 3) metricInner c u = Matrix.diagonal (weight u) := by
  ext i j
  unfold metricMatrix coordVector
  change metricInner (q u)
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart c).symm u (EuclideanSpace.single i 1))
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart c).symm u (EuclideanSpace.single j 1)) = _
  rw [mfderiv_torusChart_symm c u hu]
  change metricInner (q u) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  simp only [metricInner_apply, torusWeight_q, EuclideanSpace.single_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro b _ hbi
    simp [hbi, eq_comm]
  · simp

private def torusMetric : SmoothMetric 3 Torus.{v} where
  inner := metricInner
  symm x u v := by
    change metricInner x (show E from u) (show E from v) =
      metricInner x (show E from v) (show E from u)
    rw [metricInner_apply, metricInner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  pos x u hu := by
    obtain ⟨z, rfl⟩ := q_surjective x
    have hne : ∃ i, (show E from u) i ≠ 0 := by
      by_contra! h
      apply hu
      change (show E from u) = 0
      exact PiLp.ext h
    obtain ⟨i, hi⟩ := hne
    change metricInner (q z) (show E from u) (show E from u) > 0
    rw [metricInner_apply]
    simp only [torusWeight_q]
    refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ _, ?_⟩
    · intro j _
      rw [mul_assoc]
      exact mul_nonneg (weight_pos z j).le (mul_self_nonneg _)
    · rw [mul_assoc, ← sq]
      exact mul_pos (weight_pos z i) (sq_pos_of_ne_zero hi)
  smooth c i j := by
    have h : ContDiff ℝ ∞ (fun u => Matrix.diagonal (weight u) i j) := by
      by_cases hij : i = j
      · simp [Matrix.diagonal_apply, hij, contDiff_weight]
      · simp [Matrix.diagonal_apply, hij, contDiff_const]
    exact h.contDiffOn.congr (fun u hu => congrFun (congrFun (metricMatrix_eq_diag c u hu) i) j)

private theorem inverse_weights (w : Fin 3 → ℝ) (hw : ∀ i, w i ≠ 0) :
    Ring.inverse w = fun i => (w i)⁻¹ := by
  let u : (Fin 3 → ℝ)ˣ :=
    ⟨w, fun i => (w i)⁻¹, funext (fun i => mul_inv_cancel₀ (hw i)),
      funext (fun i => inv_mul_cancel₀ (hw i))⟩
  exact Ring.inverse_unit u

private theorem tensor_diagonal {k : ℕ} (w : Fin 3 → ℝ) (hw : ∀ i, w i ≠ 0)
    (A : (Fin k → Fin 3) → Fin 3 → ℝ) :
    tensorNormSq (Matrix.diagonal w) A =
      ∑ i : Fin k → Fin 3, ∑ a : Fin 3, (∏ r : Fin k, (w (i r))⁻¹) * w a * (A i a) ^ 2 := by
  classical
  unfold tensorNormSq
  rw [Matrix.inv_diagonal, inverse_weights w hw]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, Pi.inv_apply, Ring.inverse_eq_inv]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single a]
    · rw [Matrix.diagonal_apply_eq]
      ring
    · intro b _ hab
      rw [Matrix.diagonal_apply_ne _ hab.symm]
      ring
    · simp
  · intro j _ hji
    have h : ∃ r, i r ≠ j r := by
      by_contra! hh
      exact hji (funext hh).symm
    obtain ⟨r, hr⟩ := h
    have hz : (∏ r : Fin k, Matrix.diagonal (fun b => (w b)⁻¹) (i r) (j r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r)
        (Matrix.diagonal_apply_ne (fun j => (w j)⁻¹) hr)
    simp only [hz, zero_mul, Finset.sum_const_zero]
  · simp

private theorem D_eqOn {f g : E → ℝ} {c : Torus.{v}} {u : E}
    (hu : u ∈ (torusChart c).target) (h : EqOn f g (torusChart c).target) (i : Fin 3) :
    coordDeriv i f u = coordDeriv i g u := by
  have hh : f =ᶠ[𝓝 u] g := Filter.mem_of_superset ((torusChart c).open_target.mem_nhds hu) (fun _ hz => h hz)
  simp only [coordDeriv, hh.fderiv_eq]

private theorem D_coord (i j : Fin 3) (f : ℝ → ℝ) (u : E)
    (hf : DifferentiableAt ℝ f (u j)) :
    coordDeriv i (fun x : E => f (x j)) u = if i = j then deriv f (u j) else 0 := by
  have hh := hf.hasDerivAt.hasFDerivAt.comp u (proj j).hasFDerivAt
  change fderiv ℝ (f ∘ proj j) u (EuclideanSpace.single i 1) = _
  rw [hh.fderiv]
  by_cases hij : i = j <;> simp [hij, EuclideanSpace.single_apply, eq_comm]




private def warpSlope (t : ℝ) : ℝ := -Real.sin t / warp t

private def curvature (t : ℝ) : ℝ := -Real.cos t / warp t

private theorem smooth_warp : ContDiff ℝ ∞ warp := by
  unfold warp
  fun_prop

private theorem smooth_slope : ContDiff ℝ ∞ warpSlope := by
  exact (Real.contDiff_sin.neg).div smooth_warp (fun x => (warp_pos x).ne')

private theorem smooth_curvature : ContDiff ℝ ∞ curvature := by
  exact (Real.contDiff_cos.neg).div smooth_warp (fun x => (warp_pos x).ne')

private theorem hasDerivAt_warp (t : ℝ) : HasDerivAt warp (-Real.sin t) t := by
  exact (Real.hasDerivAt_cos t).const_add 2

private theorem deriv_slope_add_sq (t : ℝ) : deriv warpSlope t + warpSlope t ^ 2 = curvature t := by
  have h := (Real.hasDerivAt_sin t).neg.div (hasDerivAt_warp t) (warp_pos t).ne'
  rw [show deriv warpSlope t = _ from h.deriv]
  unfold warpSlope curvature
  field_simp [(warp_pos t).ne']
  simp only [Pi.neg_apply]
  ring

private theorem deriv_metric_entry (c : Torus.{v}) (u : E) (hu : u ∈ (torusChart c).target)
    (i j b : Fin 3) :
    coordDeriv i (fun z => metricMatrix torusMetric.inner c z j b) u =
      if i = 0 ∧ j = 1 ∧ b = 1 then -(2 * warp (u 0) * Real.sin (u 0)) else 0 := by
  change coordDeriv i (fun z => metricMatrix metricInner c z j b) u = _
  rw [D_eqOn hu (g := fun z => Matrix.diagonal (weight z) j b)
    (fun z hz => congrFun (congrFun (metricMatrix_eq_diag c z hz) j) b)]
  by_cases hjb : j = b
  · subst b
    by_cases hj : j = 1
    · subst j
      simp only [Matrix.diagonal_apply_eq, weight, if_true, and_true]
      rw [D_coord _ 0 (fun x => warp x ^ 2) u (((hasDerivAt_warp (u 0)).pow 2).differentiableAt)]
      have hd : HasDerivAt (fun x => warp x ^ 2) _ (u 0) := (hasDerivAt_warp (u 0)).pow 2
      rw [hd.deriv]
      split <;> ring
    · simp only [Matrix.diagonal_apply_eq, weight, hj, if_false, false_and, and_false, coordDeriv]
      simp
  · have h : ¬(i = 0 ∧ j = 1 ∧ b = 1) := fun H => hjb (H.2.1.trans H.2.2.symm)
    simp only [Matrix.diagonal_apply_ne _ hjb, h, if_false, coordDeriv]
    simp

private def gamma (u : E) (i j a : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ a = 1 then warpSlope (u 0)
  else if i = 1 ∧ j = 1 ∧ a = 0 then warp (u 0) * Real.sin (u 0)
  else 0

private theorem gamma_symm (u : E) (i j a : Fin 3) : gamma u i j a = gamma u j i a := by
  simp only [gamma]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> (simp only [Fin.ext_iff] <;> norm_num)

private theorem christoffel_eq_gamma (c : Torus.{v}) (u : E) (hu : u ∈ (torusChart c).target)
    (i j a : Fin 3) : christoffel torusMetric c u i j a = gamma u i j a := by
  unfold christoffel
  dsimp only
  rw [show metricMatrix torusMetric.inner c u = Matrix.diagonal (weight u) from
    metricMatrix_eq_diag c u hu, Matrix.inv_diagonal,
    inverse_weights _ (fun i => (weight_pos u i).ne')]
  simp_rw [deriv_metric_entry c u hu]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      norm_num [gamma, weight, warpSlope, Fin.isValue] <;>
      try (field_simp [(warp_pos (u 0)).ne'] <;> ring)
  · intro b _ hba
    rw [Matrix.diagonal_apply_ne _ hba.symm, zero_mul]
  · simp

private def cov (A : OneForm 3 Torus.{v}) (i j a : Fin 3) (u : E) : ℝ :=
  coordDeriv i (lifted A j a) u +
    ∑ b : Fin 3, (gamma u i b a * lifted A j b u - gamma u i j b * lifted A b a u)

private def extComponent (A : OneForm 3 Torus.{v}) (i j a : Fin 3) (u : E) : ℝ :=
  cov A i j a u - cov A j i a u

private theorem covariant_eq_cov (A : OneForm 3 Torus.{v}) (c : Torus.{v}) (u : E)
    (hu : u ∈ (torusChart c).target) (i j a : Fin 3) :
    covariantComponent torusMetric A c u i j a = cov A i j a u := by
  unfold covariantComponent cov
  simp only [christoffel_eq_gamma c u hu, formComponent_eq_lifted A c _ _ hu,
    D_eqOn hu (fun _ hz => formComponent_eq_lifted A c _ _ hz)]

private theorem contDiff_gamma (i j a : Fin 3) : ContDiff ℝ ∞ fun u => gamma u i j a := by
  unfold gamma
  split
  · exact smooth_slope.comp (proj 0).contDiff
  · split
    · exact smooth_warp.comp (proj 0).contDiff |>.mul (Real.contDiff_sin.comp (proj 0).contDiff)
    · exact contDiff_const

private theorem contDiff_cov (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A) (i j a : Fin 3) :
    ContDiff ℝ ∞ (cov A i j a) := by
  have hs := (smooth_iff_lifted A).1 hA
  have hd : ContDiff ℝ ∞ (coordDeriv i (lifted A j a)) :=
    contDiffOn_univ.mp (smooth_D isOpen_univ (hs j a).contDiffOn)
  unfold cov
  apply hd.add
  exact ContDiff.sum (s := Finset.univ) (fun b _ => ((contDiff_gamma i b a).mul (hs j b)).sub
    ((contDiff_gamma i j b).mul (hs b a)))

private theorem smooth_sub (A B : OneForm 3 Torus.{v}) (hA : SmoothOneForm A)
    (hB : SmoothOneForm B) : SmoothOneForm (A - B) := by
  apply (smooth_iff_lifted _).2
  intro i a
  rw [lifted_sub]
  exact ((smooth_iff_lifted _).1 hA i a).sub ((smooth_iff_lifted _).1 hB i a)

private theorem cov_sub (A B : OneForm 3 Torus.{v}) (hA : SmoothOneForm A)
    (hB : SmoothOneForm B) (i j a : Fin 3) (u : E) :
    cov (A - B) i j a u = cov A i j a u - cov B i j a u := by
  have hh := (smooth_iff_lifted _).1 hA j a |>.differentiable (by simp) u
  have hh' := (smooth_iff_lifted _).1 hB j a |>.differentiable (by simp) u
  unfold cov
  simp only [lifted_sub, coordDeriv, fderiv_sub hh hh', ContinuousLinearMap.sub_apply,
    Pi.sub_apply, mul_sub]
  simp_rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring,
    Finset.sum_sub_distrib]
  ring

private theorem extComponent_sub (A B : OneForm 3 Torus.{v}) (hA : SmoothOneForm A)
    (hB : SmoothOneForm B) (i j a : Fin 3) (u : E) :
    extComponent (A - B) i j a u = extComponent A i j a u - extComponent B i j a u := by
  simp only [extComponent, cov_sub A B hA hB]
  ring

private theorem extComponent_swap (A : OneForm 3 Torus.{v}) (i j a : Fin 3) (u : E) :
    extComponent A j i a u = -extComponent A i j a u := by
  simp [extComponent]

private theorem extComponent_simple (A : OneForm 3 Torus.{v}) (i j a : Fin 3) (u : E) :
    extComponent A i j a u = coordDeriv i (lifted A j a) u - coordDeriv j (lifted A i a) u +
      ∑ b : Fin 3, (gamma u i b a * lifted A j b u - gamma u j b a * lifted A i b u) := by
  simp only [extComponent, cov, Finset.sum_sub_distrib, gamma_symm u j i]
  ring

private theorem extComponent_xy (A : OneForm 3 Torus.{v}) :
    extComponent A 0 1 1 = xy (fun u => warpSlope (u 0)) (lifted A 0 0) (lifted A 0 1)
      (lifted A 1 1) := by
  funext u
  norm_num [extComponent_simple, gamma, Fin.sum_univ_three, xy, D, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide] <;> ring

private theorem extComponent_yz (A : OneForm 3 Torus.{v}) :
    extComponent A 1 2 1 = yz (fun u => warpSlope (u 0)) (lifted A 2 0) (lifted A 1 1)
      (lifted A 2 1) := by
  funext u
  norm_num [extComponent_simple, gamma, Fin.sum_univ_three, yz, D, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide] <;> ring

private theorem extComponent_xz (A : OneForm 3 Torus.{v}) :
    extComponent A 0 2 1 = xz (fun u => warpSlope (u 0)) (lifted A 0 1) (lifted A 2 1) := by
  funext u
  norm_num [extComponent_simple, gamma, Fin.sum_univ_three, xz, D, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide] <;> ring

private theorem extComponent_xz_first (A : OneForm 3 Torus.{v}) :
    extComponent A 0 2 0 = xzFirst (lifted A 0 0) (lifted A 2 0) := by
  funext u
  norm_num [extComponent_simple, gamma, Fin.sum_univ_three, xzFirst, D, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide] <;> ring

private theorem lifted_curvature_identity (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A) (u : E) :
    D 2 (extComponent A 0 1 1) u + D 0 (extComponent A 1 2 1) u -
        D 1 (extComponent A 0 2 1) u +
        warpSlope (u 0) * (extComponent A 1 2 1 u - extComponent A 0 2 0 u) =
      curvature (u 0) * lifted A 2 0 u := by
  have hA' := (smooth_iff_lifted A).1 hA
  have hpd : DifferentiableAt ℝ warpSlope (u 0) := smooth_slope.differentiable (by simp) _
  have hp : ContDiff ℝ ∞ (fun u : E => warpSlope (u 0)) := smooth_slope.comp (proj 0).contDiff
  rw [extComponent_xy, extComponent_yz, extComponent_xz, extComponent_xz_first,
    curvature_identity isOpen_univ hp.contDiffOn (hA' 0 0).contDiffOn (hA' 2 0).contDiffOn
      (hA' 0 1).contDiffOn (hA' 1 1).contDiffOn (hA' 2 1).contDiffOn (mem_univ u)
      (by norm_num [D, D_coord 1 0 _ u hpd]) (by simp [D, D_coord 2 0 _ u hpd, show (2 : Fin 3) ≠ 0 by decide])]
  simp only [D, D_coord 0 0 _ u hpd, if_true, deriv_slope_add_sq]



private def primary : Torus.{v} := ⟨fun _ => (Real.pi : Real.Angle)⟩

private theorem torus_cover : ∃ (m : ℕ) (cs : Fin (m + 1) → Torus.{v}),
    cs 0 = primary ∧ ∀ x, ∃ s, x ∈ (chartAt E (cs s)).source := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : Torus.{v} => (torusChart c).source) (fun c => (torusChart c).open_source) (by
      intro x _
      exact mem_iUnion.2 ⟨x, mem_chart_source E x⟩)
  let e := Fintype.equivFin ↥t
  refine ⟨Fintype.card ↥t, Fin.cases primary (fun j => (e.symm j : Torus.{v})), rfl, ?_⟩
  intro x
  obtain ⟨c, hc⟩ := mem_iUnion.1 (ht (mem_univ x))
  obtain ⟨hct, hxc⟩ := mem_iUnion.1 hc
  refine ⟨(e ⟨c,hct⟩).succ, ?_⟩
  simpa only [Fin.cases_succ, e.symm_apply_apply] using (show x ∈ (chartAt E c).source from hxc)


private def cube (s : Set ℝ) : Set E := {u | ∀ i : Fin 3, u i ∈ s}

private def primaryCube : Set E := cube (Ioo 0 (2 * Real.pi))

private def largeCube : Set E := cube (Icc 0 (3 * Real.pi))

private theorem measurable_cube {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (cube s) := by
  have h : cube s = ⋂ i : Fin 3, (proj i) ⁻¹' s := by ext x; simp [cube]
  rw [h]
  exact MeasurableSet.iInter (fun i => (proj i).continuous.measurable hs)

private theorem compact_largeCube : IsCompact largeCube := by
  have heq : largeCube = (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)) ⁻¹'
      pi univ (fun _ => Icc 0 (3 * Real.pi)) := by
    ext u
    simp [largeCube, cube, Pi.le_def, forall_and] <;> rfl
  rw [heq]
  apply (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem target_subset_large (c : Torus.{v}) : (torusChart c).target ⊆ largeCube := by
  intro u hu i
  have hi := (torusChart_target c u).1 hu i
  unfold cut at hi
  split at hi <;> constructor <;> linarith [Real.pi_pos, hi.1, hi.2]

private theorem primary_target : (torusChart (primary : Torus.{v})).target = primaryCube := by
  ext u
  rw [torusChart_target]
  have h : (Real.pi : Real.Angle) ≠ 0 := by
    intro he
    have hc := congrArg Real.Angle.cos he
    rw [Real.Angle.cos_coe_pi, Real.Angle.cos_zero] at hc
    norm_num at hc
  simp [primary, cut, h, primaryCube, cube]

private theorem first_piece {m : ℕ} (cs : Fin (m + 1) → Torus.{v}) (h : cs 0 = primary) :
    chartPiece cs 0 = primaryCube := by
  have H : (torusChart (cs 0)).target = primaryCube := h ▸ primary_target
  change (torusChart (cs 0)).target ∩ _ = _
  simpa [Fin.not_lt_zero] using H

private theorem q_continuous : Continuous (q : E → Torus.{v}) := by
  apply continuous_uliftUp.comp
  exact continuous_pi (fun i => AddCircle.continuous_mk' (2 * Real.pi) |>.comp (proj i).continuous)

private theorem piece_subset {m : ℕ} (cs : Fin m → Torus.{v}) (s : Fin m) :
    chartPiece cs s ⊆ (torusChart (cs s)).target := inter_subset_left

private theorem measurable_piece {m : ℕ} (cs : Fin m → Torus.{v}) (s : Fin m) :
    MeasurableSet (chartPiece (n := 3) cs s) := by
  let t : {i : Fin m // i < s} → Set E :=
    fun i => q ⁻¹' ((torusChart (cs i)).source)ᶜ
  have h : chartPiece cs s = (torusChart (cs s)).target ∩ ⋂ i, t i := by
    ext u
    change (u ∈ (torusChart (cs s)).target ∧
        ∀ i, i < s → (torusChart (cs s)).symm u ∉ (torusChart (cs i)).source) ↔ _
    simp only [mem_inter_iff, mem_iInter, t, mem_preimage, mem_compl_iff, torusChart_symm,
      Subtype.forall]
  rw [h]
  exact (torusChart (cs s)).open_target.measurableSet.inter
    (MeasurableSet.iInter fun i => ((torusChart (cs i)).open_source.preimage
      (q_continuous : Continuous (q : E → Torus.{v}))).measurableSet.compl)

private theorem volume_factor (c : Torus.{v}) (u : E) (hu : u ∈ (torusChart c).target) :
    Real.sqrt (metricMatrix torusMetric.inner c u).det = warp (u 0) := by
  change Real.sqrt (metricMatrix metricInner c u).det = _
  rw [metricMatrix_eq_diag c u hu, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [weight]
  norm_num [Fin.ext_iff, Real.sqrt_sq (warp_pos (u 0)).le]

private def squareSum {k : ℕ} (F : E → (Fin k → Fin 3) → Fin 3 → ℝ) (u : E) : ℝ :=
  ∑ i : Fin k → Fin 3, ∑ a : Fin 3,
    (∏ l : Fin k, (weight u (i l))⁻¹) * weight u a * (F u i a) ^ 2

private theorem squareSum_continuous {k : ℕ} (F : E → (Fin k → Fin 3) → Fin 3 → ℝ)
    (hF : ∀ i a, Continuous (fun u => F u i a)) : Continuous (squareSum F) := by
  unfold squareSum
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro a _
  apply Continuous.mul _ ((hF i a).pow 2)
  apply Continuous.mul _ (contDiff_weight a).continuous
  exact continuous_finset_prod _ (fun l _ => (contDiff_weight (i l)).continuous.inv₀
    (fun u => (weight_pos u (i l)).ne'))

private theorem squareSum_nonneg {k : ℕ} (F : E → (Fin k → Fin 3) → Fin 3 → ℝ) (u : E) :
    0 ≤ squareSum F u := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg
    (mul_nonneg (Finset.prod_nonneg (fun l _ => inv_nonneg.mpr (weight_pos u (i l)).le))
      (weight_pos u a).le) (sq_nonneg _)

private theorem squareSum_single {k : ℕ} (F : E → (Fin k → Fin 3) → Fin 3 → ℝ)
    (u : E) (i : Fin k → Fin 3) (a : Fin 3) :
    (9 : ℝ)⁻¹ ^ k * (F u i a) ^ 2 ≤ squareSum F u := by
  have hw (j : Fin 3) : (9 : ℝ)⁻¹ ≤ (weight u j)⁻¹ :=
    inv_le_inv₀ (show 0 < (9 : ℝ) by norm_num) (weight_pos u j) |>.2 (weight_upper u j)
  have hprod : (9 : ℝ)⁻¹ ^ k ≤ ∏ l : Fin k, (weight u (i l))⁻¹ := by
    simpa using Finset.prod_le_prod (f := fun _ : Fin k => (9 : ℝ)⁻¹)
      (g := fun l => (weight u (i l))⁻¹) (s := Finset.univ)
      (fun _ _ => by norm_num) (fun j _ => hw (i j))
  have hn (j : Fin k → Fin 3) (b : Fin 3) :
      0 ≤ (∏ l : Fin k, (weight u (j l))⁻¹) * weight u b * (F u j b) ^ 2 :=
    mul_nonneg
      (mul_nonneg (Finset.prod_nonneg (fun l _ => inv_nonneg.mpr (weight_pos u (j l)).le))
        (weight_pos u b).le) (sq_nonneg _)
  calc
    _ ≤ ((∏ l : Fin k, (weight u (i l))⁻¹) * weight u a) * (F u i a) ^ 2 := by
      gcongr
      calc
        _ ≤ ∏ l : Fin k, (weight u (i l))⁻¹ := hprod
        _ ≤ _ := le_mul_of_one_le_right (Finset.prod_nonneg (fun l _ =>
          inv_nonneg.mpr (weight_pos u (i l)).le)) (weight_lower u a)
    _ ≤ ∑ b : Fin 3, (∏ l : Fin k, (weight u (i l))⁻¹) * weight u b * (F u i b) ^ 2 :=
      Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ a)
    _ ≤ _ := Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun b _ => hn j b))
      (Finset.mem_univ i)

private def valueDensity (A : OneForm 3 Torus.{v}) (u : E) : ℝ :=
  squareSum (fun u (i : Fin 1 → Fin 3) a => lifted A (i 0) a u) u

private def derivativeDensity (A : OneForm 3 Torus.{v}) (u : E) : ℝ :=
  squareSum (fun u (i : Fin 2 → Fin 3) a => cov A (i 0) (i 1) a u) u

private def exteriorDensity (A : OneForm 3 Torus.{v}) (u : E) : ℝ :=
  squareSum (fun u (i : Fin 2 → Fin 3) a => extComponent A (i 0) (i 1) a u) u / 2

private theorem exterior_eq_sum {m : ℕ} (cs : Fin m → Torus.{v}) (A : OneForm 3 Torus.{v}) :
    exteriorL2NormSq torusMetric cs A =
      ∑ s : Fin m, ∫ u in chartPiece cs s, exteriorDensity A u * warp (u 0) := by
  unfold exteriorL2NormSq integrate
  apply Finset.sum_congr rfl
  intro s _
  apply setIntegral_congr_fun (measurable_piece cs s)
  intro u hu
  have ht := piece_subset cs s hu
  dsimp only
  rw [volume_factor _ _ ht]
  change tensorNormSq (k := 2) (metricMatrix metricInner (cs s) u) _ / 2 * warp (u 0) = _
  rw [metricMatrix_eq_diag _ _ ht, tensor_diagonal _ (fun a => (weight_pos u a).ne')]
  simp only [covariant_eq_cov _ _ _ ht, exteriorDensity, squareSum, extComponent]

private theorem h1_eq_sum {m : ℕ} (cs : Fin m → Torus.{v}) (A : OneForm 3 Torus.{v}) :
    h1NormSq torusMetric cs A =
      ∑ s : Fin m, ∫ u in chartPiece cs s, (valueDensity A u + derivativeDensity A u) * warp (u 0) := by
  unfold h1NormSq integrate
  apply Finset.sum_congr rfl
  intro s _
  apply setIntegral_congr_fun (measurable_piece cs s)
  intro u hu
  have ht := piece_subset cs s hu
  dsimp only
  rw [volume_factor _ _ ht]
  change (tensorNormSq (k := 1) (metricMatrix metricInner (cs s) u) _ +
    tensorNormSq (k := 2) (metricMatrix metricInner (cs s) u) _) * warp (u 0) = _
  rw [metricMatrix_eq_diag _ _ ht, tensor_diagonal _ (fun a => (weight_pos u a).ne'),
    tensor_diagonal _ (fun a => (weight_pos u a).ne')]
  simp only [formComponent_eq_lifted _ _ _ _ ht, covariant_eq_cov _ _ _ ht, valueDensity,
    derivativeDensity, squareSum]

private theorem integral_on_piece {m : ℕ} (cs : Fin m → Torus.{v}) (s : Fin m) {f : E → ℝ}
    (hf : Continuous f) : IntegrableOn f (chartPiece cs s) :=
  (hf.continuousOn.integrableOn_compact compact_largeCube).mono_set
    ((piece_subset cs s).trans (target_subset_large (cs s)))

private theorem exterior_continuous (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A) :
    Continuous (exteriorDensity A) := by
  unfold exteriorDensity
  exact (squareSum_continuous _ (fun i a => (contDiff_cov A hA (i 0) (i 1) a).continuous.sub
    (contDiff_cov A hA (i 1) (i 0) a).continuous)).div_const 2

private theorem h1_continuous (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A) :
    Continuous (fun u => valueDensity A u + derivativeDensity A u) := by
  exact (squareSum_continuous _ (fun i a => ((smooth_iff_lifted _).1 hA (i 0) a).continuous)).add
    (squareSum_continuous _ (fun i a => (contDiff_cov A hA (i 0) (i 1) a).continuous))

private theorem primary_subset_large : primaryCube ⊆ largeCube :=
  (primary_target.{0} ▸ target_subset_large (primary : Torus.{0}))

private theorem integral_component_bound {m : ℕ} (cs : Fin (m + 1) → Torus.{v}) (hcs : cs 0 = primary)
    (f density : E → ℝ) (hf : Continuous f) (hd : Continuous density) (hn : ∀ u, 0 ≤ density u)
    (c : ℝ) (hc : ∀ u, f u ^ 2 ≤ c * density u) (hc₀ : 0 ≤ c) :
    (∫ u in primaryCube, f u ^ 2) ≤
      c * ∑ s : Fin (m + 1), ∫ u in chartPiece cs s, density u := by
  rw [← first_piece cs hcs]
  calc
    _ ≤ ∫ u in chartPiece cs 0, c * density u :=
      setIntegral_mono_on (integral_on_piece cs 0 (hf.pow 2))
        (integral_on_piece cs 0 (continuous_const.mul hd)) (measurable_piece cs 0) (fun u _ => hc u)
    _ = c * (∫ u in chartPiece cs 0, density u) := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc₀
      exact Finset.single_le_sum
        (f := fun s : Fin (m + 1) => ∫ u in chartPiece cs s, density u)
        (fun _ _ => integral_nonneg hn) (Finset.mem_univ 0)

private theorem exterior_component_bound {m : ℕ} (cs : Fin (m + 1) → Torus.{v}) (hcs : cs 0 = primary)
    (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A) (i j a : Fin 3) :
    (∫ u in primaryCube, extComponent A i j a u ^ 2) ≤ 162 * exteriorL2NormSq torusMetric cs A := by
  rw [exterior_eq_sum]
  have he : Continuous (extComponent A i j a) :=
    (contDiff_cov A hA i j a).continuous.sub (contDiff_cov A hA j i a).continuous
  have hd : Continuous (fun u : E => exteriorDensity A u * warp (u 0)) :=
    (exterior_continuous A hA).mul (smooth_warp.comp (proj 0).contDiff).continuous
  apply integral_component_bound cs hcs _ _ he hd
  · intro u
    exact mul_nonneg (div_nonneg (squareSum_nonneg _ _) (by norm_num)) (warp_pos _).le
  · intro u
    have h₁ := squareSum_single (fun u (i : Fin 2 → Fin 3) a => extComponent A (i 0) (i 1) a u)
      u ![i,j] a
    change (9 : ℝ)⁻¹ ^ 2 * extComponent A i j a u ^ 2 ≤ _ at h₁
    have h₂ := le_mul_of_one_le_right (div_nonneg (squareSum_nonneg
      (fun u (i : Fin 2 → Fin 3) a => extComponent A (i 0) (i 1) a u) u) (show 0 ≤ (2 : ℝ) by norm_num))
      (warp_lower (u 0))
    unfold exteriorDensity
    linarith
  · norm_num

private theorem h1_component_bound {m : ℕ} (cs : Fin (m + 1) → Torus.{v}) (hcs : cs 0 = primary)
    (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A) (i a : Fin 3) :
    (∫ u in primaryCube, lifted A i a u ^ 2) ≤ 9 * h1NormSq torusMetric cs A := by
  rw [h1_eq_sum]
  have he := ((smooth_iff_lifted _).1 hA i a).continuous
  have hd : Continuous (fun u : E => (valueDensity A u + derivativeDensity A u) * warp (u 0)) :=
    (h1_continuous A hA).mul (smooth_warp.comp (proj 0).contDiff).continuous
  apply integral_component_bound cs hcs _ _ he hd
  · intro u
    exact mul_nonneg (add_nonneg (squareSum_nonneg _ _) (squareSum_nonneg _ _)) (warp_pos _).le
  · intro u
    have h₁ := squareSum_single (fun u (i : Fin 1 → Fin 3) a => lifted A (i 0) a u)
      u (fun _ => i) a
    have hn : 0 ≤ valueDensity A u + derivativeDensity A u :=
      add_nonneg (squareSum_nonneg _ _) (squareSum_nonneg _ _)
    have h₂ := le_mul_of_one_le_right hn (warp_lower (u 0))
    have h₃ : 0 ≤ derivativeDensity A u := squareSum_nonneg _ _
    change (9 : ℝ)⁻¹ ^ 1 * lifted A i a u ^ 2 ≤ valueDensity A u at h₁
    linarith
  · norm_num


private theorem smooth_transition : ContDiff ℝ ∞ Real.smoothTransition :=
  contDiff_infty.mpr (fun _ => Real.smoothTransition.contDiff)

private def approx (k : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((k : ℝ) * Real.sin t)

private theorem smooth_approx (k : ℕ) : ContDiff ℝ ∞ (approx k) :=
  smooth_transition.comp (contDiff_const.mul Real.contDiff_sin)

private theorem deriv_approx (k : ℕ) (t : ℝ) :
    deriv (approx k) t = deriv Real.smoothTransition ((k : ℝ) * Real.sin t) *
      ((k : ℝ) * Real.cos t) :=
  ((smooth_transition.differentiable (by simp) _).hasDerivAt.comp t
    ((Real.hasDerivAt_sin t).const_mul (k : ℝ))).deriv

private def input (k : ℕ) : OneForm 3 Torus.{v} := fun x =>
  let h := Real.smoothTransition ((k : ℝ) * Real.Angle.sin (x.down 2))
  let dh := deriv Real.smoothTransition ((k : ℝ) * Real.Angle.sin (x.down 2)) *
    ((k : ℝ) * Real.Angle.cos (x.down 2))
  let p := -Real.Angle.sin (x.down 0) / (2 + Real.Angle.cos (x.down 0))
  (proj 1).smulRight ((p * h) • EuclideanSpace.single 1 1) +
    (proj 2).smulRight (dh • EuclideanSpace.single 0 1)

private theorem lifted_input (k : ℕ) (i a : Fin 3) (u : E) :
    lifted (input.{v} k) i a u =
      (if i = 1 ∧ a = 1 then warpSlope (u 0) * approx k (u 2) else 0) +
      (if i = 2 ∧ a = 0 then deriv (approx k) (u 2) else 0) := by
  change (show E from input.{v} k (q u) (EuclideanSpace.single i 1)) a = _
  change (((proj 1).smulRight ((warpSlope (u 0) * approx k (u 2)) • EuclideanSpace.single 1 1) +
    (proj 2).smulRight ((deriv Real.smoothTransition ((k : ℝ) * Real.sin (u 2)) *
      ((k : ℝ) * Real.cos (u 2))) • (EuclideanSpace.single 0 1 : E)) : E →L[ℝ] E)
        (EuclideanSpace.single i 1)) a = _
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
    q, Real.Angle.sin_coe, Real.Angle.cos_coe, warpSlope, warp, approx, deriv_approx]
  by_cases i1 : i = 1 <;> by_cases i2 : i = 2 <;>
    by_cases a1 : a = 1 <;> by_cases a0 : a = 0 <;>
    simp [i1, i2, a1, a0, eq_comm]

private theorem smooth_input (k : ℕ) : SmoothOneForm (input.{v} k) := by
  apply (smooth_iff_lifted _).2
  intro i a
  have hh : lifted (input.{v} k) i a = fun u =>
      (if i = 1 ∧ a = 1 then warpSlope (u 0) * approx k (u 2) else 0) +
      (if i = 2 ∧ a = 0 then deriv (approx k) (u 2) else 0) :=
    funext (lifted_input k i a)
  rw [hh]
  apply ContDiff.add
  · split
    · exact (smooth_slope.comp (proj 0).contDiff).mul ((smooth_approx k).comp (proj 2).contDiff)
    · exact contDiff_const
  · split
    · exact (ContDiff.deriv' (n := ∞) (by simpa using smooth_approx k)).comp (proj 2).contDiff
    · exact contDiff_const

private theorem D_const (i : Fin 3) (c : ℝ) (u : E) : D i (fun _ => c) u = 0 := by
  simp [D, coordDeriv]

private theorem D_input (k : ℕ) (l i a : Fin 3) (u : E) :
    D l (lifted (input.{v} k) i a) u =
      (if i = 1 ∧ a = 1 then
        (if l = 0 then deriv warpSlope (u 0) * approx k (u 2) else 0) +
        (if l = 2 then warpSlope (u 0) * deriv (approx k) (u 2) else 0)
       else 0) +
      (if i = 2 ∧ a = 0 ∧ l = 2 then deriv (deriv (approx k)) (u 2) else 0) := by
  have hpd := smooth_slope.differentiable (by simp) (u 0)
  have hud := (smooth_approx k).differentiable (by simp) (u 2)
  have hudd := (ContDiff.deriv' (n := ∞) (by simpa using smooth_approx k)).differentiable (by simp) (u 2)
  have hpf := (smooth_slope.comp (proj 0).contDiff).differentiable (by simp) u
  have huf := ((smooth_approx k).comp (proj 2).contDiff).differentiable (by simp) u
  have h0 : ¬ ((1 : Fin 3) = 2) := by decide
  have h1 : ¬ ((2 : Fin 3) = 1) := by decide
  by_cases h : i = 1 ∧ a = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [show lifted (input.{v} k) 1 1 = fun v => warpSlope (v 0) * approx k (v 2) by
      funext v; simp [lifted_input, h0]]
    simp only [true_and, h0, false_and, if_false, if_true, add_zero]
    have hpf' : DifferentiableAt ℝ (fun v : E => warpSlope (v 0)) u := hpf
    have huf' : DifferentiableAt ℝ (fun v : E => approx k (v 2)) u := huf
    have hprod : HasFDerivAt (fun v : E => warpSlope (v 0) * approx k (v 2)) _ u :=
      hpf'.hasFDerivAt.mul huf'.hasFDerivAt
    simp only [D, coordDeriv, hprod.fderiv, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    change warpSlope (u 0) * coordDeriv l (fun v => approx k (v 2)) u +
      approx k (u 2) * coordDeriv l (fun v => warpSlope (v 0)) u = _
    rw [D_coord l 0 _ u hpd, D_coord l 2 _ u hud]
    split <;> split <;> ring
  · by_cases h' : i = 2 ∧ a = 0
    · obtain ⟨rfl, rfl⟩ := h'
      rw [show lifted (input.{v} k) 2 0 = fun v => deriv (approx k) (v 2) by
        funext v; simp [lifted_input, h1]]
      simp only [h1, false_and, if_false, if_true, true_and, zero_add, D]
      exact D_coord l 2 _ u hudd
    · have h'' : ¬ (i = 2 ∧ a = 0 ∧ l = 2) := fun H => h' ⟨H.1, H.2.1⟩
      rw [show lifted (input.{v} k) i a = fun _ => 0 by
        funext v; simp [lifted_input, h, h']]
      simp only [h, h'', if_false, add_zero, D_const]

private theorem extComponent_input (k : ℕ) (i j a : Fin 3) (u : E) :
    extComponent (input.{v} k) i j a u =
      if i = 0 ∧ j = 1 ∧ a = 1 then curvature (u 0) * approx k (u 2)
      else if i = 1 ∧ j = 0 ∧ a = 1 then -(curvature (u 0) * approx k (u 2))
      else 0 := by
  rw [extComponent_simple]
  change D i (lifted (input.{v} k) j a) u - D j (lifted (input.{v} k) i a) u + _ = _
  rw [D_input, D_input, Fin.sum_univ_three]
  simp only [lifted_input, gamma]
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [Fin.ext_iff] <;>
    try rw [← deriv_slope_add_sq (u 0)] <;> ring



private theorem abs_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  calc
    |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x * g x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x))
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp only [norm_mul]
    _ ≤ _ := by
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by norm_num; exact hf) (by norm_num; exact hg)
      simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private theorem tendsto_pairing_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (hzero : Tendsto (fun k => ∫ x, f k x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x * g x ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hzero).mul_const
    (Real.sqrt (∫ x, g x ^ 2 ∂μ))
  simp only [Real.sqrt_zero, zero_mul, Function.comp_def] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => abs_integral_mul_le (hf k) hg) h

private theorem continuous_D {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (coordDeriv i f) := by
  unfold coordDeriv
  exact (hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const

private theorem integrate_D_mul {s : Set E} {f t : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : ContDiff ℝ ∞ t) (hts : tsupport t ⊆ s)
    (htc : HasCompactSupport t) (i : Fin 3) :
    (∫ x in s, coordDeriv i f x * t x) = - ∫ x in s, f x * coordDeriv i t x := by
  let e : E := EuclideanSpace.single i 1
  have hDt : HasCompactSupport (coordDeriv i t) := htc.fderiv_apply ℝ e
  have hDts : tsupport (coordDeriv i t) ⊆ s := (tsupport_fderiv_apply_subset ℝ e).trans hts
  have h1 : Integrable (fun x => coordDeriv i t x * f x) :=
    ((continuous_D ht i).mul hf.continuous).integrable_of_hasCompactSupport hDt.mul_right
  have h2 : Integrable (fun x => t x * coordDeriv i f x) :=
    (ht.continuous.mul (continuous_D hf i)).integrable_of_hasCompactSupport htc.mul_right
  have h3 : Integrable (fun x => t x * f x) :=
    (ht.continuous.mul hf.continuous).integrable_of_hasCompactSupport htc.mul_right
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := e) h1 h2 h3
    (fun x _ => ht.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hts h)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hDts h)), mul_zero])]
  simpa only [coordDeriv, e, mul_comm] using heq

private theorem smooth_memLp_on {s K : Set E} (hs : MeasurableSet s) (hK : IsCompact K)
    (hsub : s ⊆ K) {f : E → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict s) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ((hf.pow 2).continuousOn.integrableOn_compact hK).mono_set hsub

private theorem curvature_test_bound {s K : Set E} (hs : MeasurableSet s)
    (hK : IsCompact K) (hsub : s ⊆ K)
    (p r : E → ℝ) (hp : ContDiff ℝ ∞ p) (hr : ContDiff ℝ ∞ r)
    (F G H J U : ℕ → E → ℝ) (f : E → ℝ) (C : ℝ)
    (hF : ∀ k, ContDiff ℝ ∞ (F k)) (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (hH : ∀ k, ContDiff ℝ ∞ (H k)) (hJ : ∀ k, ContDiff ℝ ∞ (J k))
    (hU : ∀ k, ContDiff ℝ ∞ (U k)) (hf : MemLp f 2 (volume.restrict s)) (hC : 0 ≤ C)
    (hidentity : ∀ k x, x ∈ s →
      D 2 (F k) x + D 0 (G k) x - D 1 (H k) x + p x * (G k x - J k x) = r x * U k x)
    (hFt : Tendsto (fun k => ∫ x in s, (F k x - f x) ^ 2) atTop (𝓝 0))
    (hGt : Tendsto (fun k => ∫ x in s, G k x ^ 2) atTop (𝓝 0))
    (hHt : Tendsto (fun k => ∫ x in s, H k x ^ 2) atTop (𝓝 0))
    (hJt : Tendsto (fun k => ∫ x in s, J k x ^ 2) atTop (𝓝 0))
    (hUt : ∀ᶠ k in atTop, (∫ x in s, U k x ^ 2) ≤ C)
    {t : E → ℝ} (ht : ContDiff ℝ ∞ t) (hts : tsupport t ⊆ s) (htc : HasCompactSupport t) :
    |∫ x in s, f x * D 2 t x| ≤ Real.sqrt C * Real.sqrt (∫ x in s, (r x * t x) ^ 2) := by
  let μ : Measure E := volume.restrict s
  have hL {v : E → ℝ} (hv : Continuous v) : MemLp v 2 μ :=
    smooth_memLp_on hs hK hsub hv
  have hi {v w : E → ℝ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
      Integrable (fun x => v x * w x) μ := hv.integrable_mul hw
  have hDt (i : Fin 3) : MemLp (D i t) 2 μ := hL (continuous_D ht i)
  have hpt : MemLp (fun x => p x * t x) 2 μ := hL (hp.continuous.mul ht.continuous)
  have hrt : MemLp (fun x => r x * t x) 2 μ := hL (hr.continuous.mul ht.continuous)
  have hFt' := tendsto_pairing_zero (fun k => (hL (hF k).continuous).sub hf) (hDt 2) hFt
  have hFconv : Tendsto (fun k => ∫ x in s, F k x * D 2 t x) atTop
      (𝓝 (∫ x in s, f x * D 2 t x)) := by
    have hh (k : ℕ) : (∫ x in s, (F k x - f x) * D 2 t x) =
        (∫ x in s, F k x * D 2 t x) - (∫ x in s, f x * D 2 t x) := by
      simp only [sub_mul]
      exact integral_sub (hi (hL (hF k).continuous) (hDt 2)) (hi hf (hDt 2))
    apply tendsto_sub_nhds_zero_iff.1
    simpa only [Pi.sub_apply, hh, μ] using hFt'
  have hG₀ := tendsto_pairing_zero (fun k => hL (hG k).continuous) (hDt 0) hGt
  have hH₁ := tendsto_pairing_zero (fun k => hL (hH k).continuous) (hDt 1) hHt
  have hGp := tendsto_pairing_zero (fun k => hL (hG k).continuous) hpt hGt
  have hJp := tendsto_pairing_zero (fun k => hL (hJ k).continuous) hpt hJt
  have hEq (k : ℕ) :
      (∫ x in s, U k x * (r x * t x)) =
      -(∫ x in s, F k x * D 2 t x) - (∫ x in s, G k x * D 0 t x) +
       (∫ x in s, H k x * D 1 t x) + (∫ x in s, G k x * (p x * t x)) -
       (∫ x in s, J k x * (p x * t x)) := by
    have hserv {v : E → ℝ} (hv : Continuous v) : Integrable v μ :=
      hv.continuousOn.integrableOn_compact hK |>.mono_set hsub
    let vF : E → ℝ := fun x => D 2 (F k) x * t x
    let vG : E → ℝ := fun x => D 0 (G k) x * t x
    let vH : E → ℝ := fun x => D 1 (H k) x * t x
    let vGp : E → ℝ := fun x => G k x * (p x * t x)
    let vJp : E → ℝ := fun x => J k x * (p x * t x)
    have hF₁ : Integrable vF μ := hserv ((continuous_D (hF k) 2).mul ht.continuous)
    have hG₁ : Integrable vG μ := hserv ((continuous_D (hG k) 0).mul ht.continuous)
    have hH₁ : Integrable vH μ := hserv ((continuous_D (hH k) 1).mul ht.continuous)
    have hG₂ : Integrable vGp μ := hi (hL (hG k).continuous) hpt
    have hJ₂ : Integrable vJp μ := hi (hL (hJ k).continuous) hpt
    calc
      _ = ∫ x in s, D 2 (F k) x * t x + D 0 (G k) x * t x -
            D 1 (H k) x * t x + G k x * (p x * t x) - J k x * (p x * t x) := by
        apply setIntegral_congr_fun hs
        intro x hx
        linear_combination -t x * hidentity k x hx
      _ = _ := by
        change (∫ x, (vF + vG - vH + vGp - vJp) x ∂μ) = _
        have i₁ : (∫ x, (vF + vG - vH + vGp - vJp) x ∂μ) =
            (∫ x, (vF + vG - vH + vGp) x ∂μ) - ∫ x, vJp x ∂μ :=
          integral_sub (((hF₁.add hG₁).sub hH₁).add hG₂) hJ₂
        have i₂ : (∫ x, (vF + vG - vH + vGp) x ∂μ) =
            (∫ x, (vF + vG - vH) x ∂μ) + ∫ x, vGp x ∂μ :=
          integral_add ((hF₁.add hG₁).sub hH₁) hG₂
        have i₃ : (∫ x, (vF + vG - vH) x ∂μ) =
            (∫ x, (vF + vG) x ∂μ) - ∫ x, vH x ∂μ :=
          integral_sub (hF₁.add hG₁) hH₁
        have i₄ : (∫ x, (vF + vG) x ∂μ) =
            (∫ x, vF x ∂μ) + ∫ x, vG x ∂μ :=
          integral_add hF₁ hG₁
        rw [i₁, i₂, i₃, i₄]
        dsimp only [vF, vG, vH, vGp, vJp, μ, D]
        rw [integrate_D_mul (hF k) ht hts htc 2,
          integrate_D_mul (hG k) ht hts htc 0, integrate_D_mul (hH k) ht hts htc 1]
        ring
  have hconv : Tendsto (fun k => ∫ x in s, U k x * (r x * t x)) atTop
      (𝓝 (-(∫ x in s, f x * D 2 t x))) := by
    simpa only [hEq, sub_zero, add_zero] using (((hFconv.neg.sub hG₀).add hH₁).add hGp).sub hJp
  have hb := hconv.abs
  rw [abs_neg] at hb
  apply le_of_tendsto hb
  filter_upwards [hUt] with k hk
  exact (abs_integral_mul_le (hL (hU k).continuous) hrt).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _))

private theorem integral_sq_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      2 * (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 ∂μ) := by
  calc
    _ ≤ ∫ x, 2 * f x ^ 2 + 2 * g x ^ 2 ∂μ :=
      integral_mono (hf.add hg).integrable_sq
        ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2))
        (fun x => by
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (f x - g x)])
    _ = _ := by
      rw [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2)]
      simp only [integral_const_mul]

private theorem integral_sq_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x) ^ 2 ∂μ) ≤
      2 * (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 ∂μ) := by
  simpa only [Pi.neg_apply, neg_sq, sub_eq_add_neg] using integral_sq_add_le hf hg.neg

private def jump (t : ℝ) : ℝ := if 0 < Real.sin t then 1 else 0

private theorem jump_mem_Icc (t : ℝ) : jump t ∈ Icc 0 1 := by
  unfold jump
  split <;> norm_num

private theorem approx_mem_Icc (k : ℕ) (t : ℝ) : approx k t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem measurable_jump : Measurable jump := by
  unfold jump
  exact measurable_const.ite (isOpen_lt continuous_const Real.continuous_sin).measurableSet measurable_const

private theorem approx_eventually_eq_jump (t : ℝ) : ∀ᶠ k in atTop, approx k t = jump t := by
  by_cases h : 0 < Real.sin t
  · filter_upwards [eventually_ge_atTop ⌈1 / Real.sin t⌉₊] with k hk
    unfold approx jump
    rw [if_pos h]
    apply Real.smoothTransition.one_of_one_le
    exact (div_le_iff₀ h).1 ((Nat.le_ceil _).trans (by exact_mod_cast hk))
  · exact Eventually.of_forall (fun k => by
      unfold approx jump
      rw [if_neg h, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h))])

private theorem approx_l2_on {s : Set E} (hs : s ⊆ largeCube) :
    Tendsto (fun k => ∫ u in s, (approx k (u 2) - jump (u 2)) ^ 2) atTop (𝓝 0) := by
  have hInt : IntegrableOn (fun _ : E => (1 : ℝ)) s :=
    (continuous_const.continuousOn.integrableOn_compact compact_largeCube).mono_set hs
  have hMeas (k : ℕ) : AEStronglyMeasurable
      (fun u : E => (approx k (u 2) - jump (u 2)) ^ 2) (volume.restrict s) :=
    ((((smooth_approx k).continuous.comp (proj 2).continuous).measurable.sub
      (measurable_jump.comp (proj 2).continuous.measurable)).pow_const 2).aestronglyMeasurable
  have hdom (k : ℕ) : ∀ᵐ u ∂volume.restrict s,
      ‖(approx k (u 2) - jump (u 2)) ^ 2‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ha := approx_mem_Icc k (u 2)
    have hj := jump_mem_Icc (u 2)
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith [ha.1, hj.2], by linarith [ha.2, hj.1]⟩)
  have ht : ∀ᵐ u ∂volume.restrict s,
      Tendsto (fun k => (approx k (u 2) - jump (u 2)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro u
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [approx_eventually_eq_jump (u 2)] with k h
    simp [h]
  simpa using tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hMeas hInt hdom ht

private theorem curvature_norm_le_one (t : ℝ) : |curvature t| ≤ 1 := by
  unfold curvature
  rw [abs_div, abs_neg, abs_of_pos (warp_pos t), div_le_one₀ (warp_pos t)]
  exact (abs_le.2 ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).trans (warp_lower t)

private theorem target_memLp :
    MemLp (fun u : E => curvature (u 0) * jump (u 2)) 2 (volume.restrict primaryCube) := by
  letI : IsFiniteMeasure (volume.restrict primaryCube) :=
    ⟨by simpa using (measure_mono primary_subset_large).trans_lt compact_largeCube.measure_lt_top⟩
  apply memLp_of_bounded (a := -1) (b := 1) _ _ 2
  · apply Eventually.of_forall
    intro u
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg (jump_mem_Icc (u 2)).1]
    exact mul_le_one₀ (curvature_norm_le_one _) (jump_mem_Icc _).1 (jump_mem_Icc _).2
  · exact (((smooth_curvature.comp (proj 0).contDiff).continuous.measurable).mul
      (measurable_jump.comp (proj 2).continuous.measurable)).aestronglyMeasurable

private theorem squareSum_upper {k : ℕ} (F : E → (Fin k → Fin 3) → Fin 3 → ℝ)
    (u : E) (d : ℝ) (h : ∀ i a, (F u i a) ^ 2 ≤ d ^ 2) :
    squareSum F u ≤ (3 : ℝ) ^ k * 3 * 9 * d ^ 2 := by
  have hprod (i : Fin k → Fin 3) : (∏ l : Fin k, (weight u (i l))⁻¹) ≤ 1 := by
    apply Finset.prod_le_one (fun l _ => inv_nonneg.mpr (weight_pos u (i l)).le)
    intro l _
    exact inv_le_one_of_one_le₀ (weight_lower u (i l))
  calc
    _ ≤ ∑ _ : Fin k → Fin 3, ∑ _ : Fin 3, (9 : ℝ) * d ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro a _
      calc
        _ ≤ 1 * 9 * d ^ 2 := by
          apply mul_le_mul _ (h i a) (sq_nonneg _) (by norm_num)
          exact mul_le_mul (hprod i) (weight_upper u a) (weight_pos u a).le zero_le_one
        _ = _ := by ring
    _ = _ := by simp [Fintype.card_fun, Nat.cast_pow, mul_assoc]

private theorem exterior_input_density_bound (p q : ℕ) (u : E) :
    exteriorDensity (input p - input q) u * warp (u 0) ≤
      729 * (approx p (u 2) - approx q (u 2)) ^ 2 := by
  let d := approx p (u 2) - approx q (u 2)
  have hb (i j a : Fin 3) : extComponent (input p - input q) i j a u ^ 2 ≤ d ^ 2 := by
    rw [extComponent_sub _ _ (smooth_input p) (smooth_input q)]
    simp only [extComponent_input]
    have hx : |curvature (u 0) * d| ≤ |d| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (curvature_norm_le_one _)
    have hx' : (curvature (u 0) * d) ^ 2 ≤ d ^ 2 := sq_le_sq.mpr hx
    split
    · simpa only [d, mul_sub] using hx'
    · split
      · convert hx' using 1 <;> dsimp [d] <;> ring
      · simp [sq_nonneg]
  have h := squareSum_upper
    (fun u (i : Fin 2 → Fin 3) a => extComponent (input p - input q) (i 0) (i 1) a u)
    u d (fun i a => hb (i 0) (i 1) a)
  have hn : 0 ≤ exteriorDensity (input p - input q) u :=
    div_nonneg (squareSum_nonneg _ _) (by norm_num)
  calc
    _ ≤ exteriorDensity (input p - input q) u * 3 :=
      mul_le_mul_of_nonneg_left (warp_upper _) hn
    _ ≤ _ := by unfold exteriorDensity; linarith [sq_nonneg d]

private theorem exterior_input_le {m : ℕ} (cs : Fin m → Torus.{v}) (p q : ℕ) :
    exteriorL2NormSq torusMetric cs (input p - input q) ≤
      (m : ℝ) * 729 * (∫ u in largeCube, (approx p (u 2) - approx q (u 2)) ^ 2) := by
  rw [exterior_eq_sum]
  calc
    _ ≤ ∑ _ : Fin m, 729 * (∫ u in largeCube, (approx p (u 2) - approx q (u 2)) ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      have hf := (exterior_continuous _ (smooth_sub _ _ (smooth_input p) (smooth_input q))).mul
        (smooth_warp.comp (proj 0).contDiff).continuous
      have hg : Continuous (fun u : E => (approx p (u 2) - approx q (u 2)) ^ 2) :=
        (((smooth_approx p).sub (smooth_approx q)).continuous.comp (proj 2).continuous).pow 2
      have hgi := hg.continuousOn.integrableOn_compact (μ := volume) compact_largeCube
      calc
        _ ≤ ∫ u in chartPiece cs s, 729 * (approx p (u 2) - approx q (u 2)) ^ 2 :=
          setIntegral_mono_on (integral_on_piece cs s hf) ((integral_on_piece cs s hg).const_mul 729)
            (measurable_piece cs s) (fun u _ => exterior_input_density_bound p q u)
        _ ≤ _ := by
          rw [integral_const_mul]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact setIntegral_mono_set hgi (Eventually.of_forall (fun _ => sq_nonneg _))
            (Eventually.of_forall (fun u hu => target_subset_large (cs s) (piece_subset cs s hu)))
    _ = _ := by simp [mul_assoc]

private theorem approx_error_memLp {s : Set E} (hs : s ⊆ largeCube) (k : ℕ) :
    MemLp (fun u : E => approx k (u 2) - jump (u 2)) 2 (volume.restrict s) := by
  letI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by simpa using (measure_mono hs).trans_lt (compact_largeCube.measure_lt_top (μ := volume))⟩
  apply memLp_of_bounded (a := -1) (b := 1) _ _ 2
  · exact Eventually.of_forall (fun u => by
      have ha := approx_mem_Icc k (u 2)
      have hj := jump_mem_Icc (u 2)
      exact ⟨by linarith [ha.1, hj.2], by linarith [ha.2, hj.1]⟩)
  · exact ((((smooth_approx k).continuous.comp (proj 2).continuous).measurable.sub
      (measurable_jump.comp (proj 2).continuous.measurable))).aestronglyMeasurable

private theorem exterior_input_cauchy {m : ℕ} (cs : Fin m → Torus.{v}) :
    CauchyFor (exteriorL2NormSq torusMetric cs) input := by
  intro ε hε
  let c : ℝ := ((m : ℝ) + 1) * 729
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 (approx_l2_on (s := largeCube) Subset.rfl)).2 _
      (show 0 < ε / (4 * c) by positivity))
  refine ⟨N, fun p q hp hq => ?_⟩
  have hdiff := integral_sq_sub_le
    (approx_error_memLp (s := largeCube) Subset.rfl p)
    (approx_error_memLp (s := largeCube) Subset.rfl q)
  simp only [sub_sub_sub_cancel_right] at hdiff
  calc
    _ ≤ (m : ℝ) * 729 *
        (∫ u in largeCube, (approx p (u 2) - approx q (u 2)) ^ 2) := exterior_input_le cs p q
    _ ≤ c * (∫ u in largeCube, (approx p (u 2) - approx q (u 2)) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
      dsimp [c]
      linarith
    _ ≤ c * (2 * (∫ u in largeCube, (approx p (u 2) - jump (u 2)) ^ 2) +
        2 * (∫ u in largeCube, (approx q (u 2) - jump (u 2)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hdiff hc.le
    _ < c * (2 * (ε / (4 * c)) + 2 * (ε / (4 * c))) := by
      apply mul_lt_mul_of_pos_left _ hc
      linarith [hN p hp, hN q hq]
    _ = ε := by field_simp; ring

private theorem smooth_extComponent (A : OneForm 3 Torus.{v}) (hA : SmoothOneForm A)
    (i j a : Fin 3) : ContDiff ℝ ∞ (extComponent A i j a) :=
  (contDiff_cov A hA i j a).sub (contDiff_cov A hA j i a)

private theorem exterior_close_component {m : ℕ} (cs : Fin (m + 1) → Torus.{v}) (hcs : cs 0 = primary)
    (B : ℕ → OneForm 3 Torus.{v}) (hB : ∀ k, SmoothOneForm (B k))
    (hclose : Tendsto (fun k => exteriorL2NormSq torusMetric cs (input k - B k)) atTop (𝓝 0))
    (i j a : Fin 3) :
    Tendsto (fun k => ∫ u in primaryCube, (extComponent (B k) i j a u -
      extComponent (input.{v} k) i j a u) ^ 2) atTop (𝓝 0) := by
  have hs (k : ℕ) :
      (∫ u in primaryCube, (extComponent (B k) i j a u - extComponent (input.{v} k) i j a u) ^ 2) =
      ∫ u in primaryCube, extComponent (input k - B k) i j a u ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      dsimp only
      rw [extComponent_sub _ _ (smooth_input k) (hB k)]
      ring)
  have hbound (k : ℕ) :
      (∫ u in primaryCube, (extComponent (B k) i j a u - extComponent (input.{v} k) i j a u) ^ 2) ≤
      162 * exteriorL2NormSq torusMetric cs (input k - B k) := by
    rw [hs]
    exact exterior_component_bound cs hcs _ (smooth_sub _ _ (smooth_input k) (hB k)) i j a
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hbound
  simpa only [mul_zero] using hclose.const_mul (162 : ℝ)

private theorem approx_curvature_l2 :
    Tendsto (fun k => ∫ u in primaryCube,
      (curvature (u 0) * approx k (u 2) - curvature (u 0) * jump (u 2)) ^ 2) atTop (𝓝 0) := by
  have hs : MeasurableSet primaryCube := measurable_cube measurableSet_Ioo
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_)
    (approx_l2_on primary_subset_large)
  have hf := smooth_memLp_on hs compact_largeCube primary_subset_large
    (((smooth_curvature.comp (proj 0).contDiff).mul ((smooth_approx k).comp (proj 2).contDiff))).continuous
  exact setIntegral_mono_on (hf.sub target_memLp).integrable_sq
    (approx_error_memLp primary_subset_large k).integrable_sq hs (fun u _ => by
      rw [← mul_sub]
      apply sq_le_sq.mpr
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (curvature_norm_le_one _))

private theorem lifted_l2_bounded {m : ℕ} (cs : Fin (m + 1) → Torus.{v}) (hcs : cs 0 = primary)
    (B : ℕ → OneForm 3 Torus.{v}) (hB : ∀ k, SmoothOneForm (B k))
    (hBc : CauchyFor (h1NormSq torusMetric cs) B) (i a : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, (∫ u in primaryCube, lifted (B k) i a u ^ 2) ≤ C := by
  obtain ⟨N, hN⟩ := hBc 1 zero_lt_one
  let C : ℝ := 2 * 9 + 2 * (∫ u in primaryCube, lifted (B N) i a u ^ 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  have hmem (j : ℕ) : MemLp (lifted (B j) i a) 2 (volume.restrict primaryCube) :=
    smooth_memLp_on (measurable_cube measurableSet_Ioo) compact_largeCube primary_subset_large
      (((smooth_iff_lifted _).1 (hB j)) i a).continuous
  have hsum := integral_sq_add_le ((hmem k).sub (hmem N)) (hmem N)
  simp only [Pi.sub_apply, sub_add_cancel] at hsum
  have hsub := h1_component_bound cs hcs _ (smooth_sub _ _ (hB k) (hB N)) i a
  rw [lifted_sub] at hsub
  simp only [Pi.sub_apply] at hsub
  have hlt := hN k N hk le_rfl
  dsimp [C]
  linarith

private def bump : ContDiffBump (Real.pi : ℝ) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

private def shrinkingBump (k : ℕ) (z : ℝ) : ℝ :=
  bump (Real.pi + ((k : ℝ) + 1) * (z - Real.pi))

private theorem smooth_shrinkingBump (k : ℕ) : ContDiff ℝ ∞ (shrinkingBump k) := by
  exact bump.contDiff.comp (by fun_prop)

private theorem shrinkingBump_vanish {k : ℕ} {z : ℝ} (hz : 1 ≤ |z - Real.pi|) :
    shrinkingBump k z = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1 ≤ |Real.pi + ((k : ℝ) + 1) * (z - Real.pi) - Real.pi|
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
  rw [mul_comm]
  exact hz.trans (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg k)))

private theorem shrinkingBump_at_pi (k : ℕ) : shrinkingBump k Real.pi = 1 := by
  have hb : bump Real.pi = 1 := bump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    exact bump.rIn_pos.le)
  simpa [shrinkingBump] using hb

private theorem shrinkingBump_tendsto {z : ℝ} (hz : z ≠ Real.pi) :
    Tendsto (fun k => shrinkingBump k z) atTop (𝓝 0) := by
  have h : 0 < |z - Real.pi| := abs_pos.2 (sub_ne_zero.2 hz)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈1 / |z - Real.pi|⌉₊] with k hk
  symm
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1 ≤ |Real.pi + ((k : ℝ) + 1) * (z - Real.pi) - Real.pi|
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
  apply (div_le_iff₀ h).1
  exact (Nat.le_ceil _).trans ((by exact_mod_cast hk : (⌈1 / |z - Real.pi|⌉₊ : ℝ) ≤ k).trans
    (le_add_of_nonneg_right zero_le_one))

private def test (k : ℕ) (u : E) : ℝ :=
  (curvature (u 0) * bump (u 0)) * bump (u 1) * shrinkingBump k (u 2)

private theorem smooth_test (k : ℕ) : ContDiff ℝ ∞ (test k) := by
  unfold test
  exact (((smooth_curvature.mul bump.contDiff).comp (proj 0).contDiff).mul
    (bump.contDiff.comp (proj 1).contDiff)).mul ((smooth_shrinkingBump k).comp (proj 2).contDiff)

private theorem test_support (k : ℕ) :
    tsupport (test k) ⊆ cube (Icc (Real.pi - 1) (Real.pi + 1)) := by
  apply closure_minimal
  · intro u hu i
    have hne : test k u ≠ 0 := hu
    have hb₀ : bump (u 0) ≠ 0 := fun h => hne (by simp [test, h])
    have hb₁ : bump (u 1) ≠ 0 := fun h => hne (by simp [test, h])
    have hb₂ : shrinkingBump k (u 2) ≠ 0 := fun h => hne (by simp [test, h])
    have hbound (z : ℝ) (h : |z - Real.pi| < 1) :
        z ∈ Icc (Real.pi - 1) (Real.pi + 1) := by
      rcases abs_lt.mp h with ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    have hb (z : ℝ) (h : bump z ≠ 0) : |z - Real.pi| < 1 := by
      have hm : z ∈ Function.support bump := h
      rw [bump.support_eq, Metric.mem_ball, Real.dist_eq] at hm
      exact hm
    fin_cases i
    · exact hbound _ (hb _ hb₀)
    · exact hbound _ (hb _ hb₁)
    · exact hbound _ (lt_of_not_ge (fun h => hb₂ (shrinkingBump_vanish h)))
  · have h : cube (Icc (Real.pi - 1) (Real.pi + 1)) =
        ⋂ i : Fin 3, (proj i) ⁻¹' Icc (Real.pi - 1) (Real.pi + 1) := by
      ext x
      simp [cube]
    rw [h]
    exact isClosed_iInter (fun i => isClosed_Icc.preimage (proj i).continuous)

private theorem test_support_primary (k : ℕ) : tsupport (test k) ⊆ primaryCube := by
  intro u hu i
  have h := test_support k hu i
  exact ⟨by linarith [h.1, Real.pi_gt_three], by linarith [h.2, Real.pi_gt_three]⟩

private theorem test_compact (k : ℕ) : HasCompactSupport (test k) :=
  compact_largeCube.of_isClosed_subset isClosed_closure
    ((test_support_primary k).trans primary_subset_large)

private theorem integral_axes (f g h : ℝ → ℝ) :
    (∫ u : E, f (u 0) * g (u 1) * h (u 2)) = (∫ x, f x) * (∫ x, g x) * (∫ x, h x) := by
  let F : Fin 3 → ℝ → ℝ := ![f, g, h]
  have heq := integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 => volume) F
  change (∫ x : Fin 3 → ℝ, ∏ i, F i (x i)) = _ at heq
  simp only [Fin.prod_univ_three, F, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at heq
  change (∫ x : Fin 3 → ℝ, f (x 0) * g (x 1) * h (x 2)) =
    (∫ x, f x) * (∫ x, g x) * (∫ x, h x) at heq
  rw [← heq]
  exact ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv.measurableEmbedding)
    (fun u : E => f (u 0) * g (u 1) * h (u 2))).symm

private theorem D_test (k : ℕ) (u : E) :
    D 2 (test k) u =
      (curvature (u 0) * bump (u 0)) * bump (u 1) * deriv (shrinkingBump k) (u 2) := by
  have hA : DifferentiableAt ℝ (fun v : E => curvature (v 0) * bump (v 0)) u :=
    ((smooth_curvature.mul bump.contDiff).comp (proj 0).contDiff).differentiable (by simp) u
  have hb : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  have hB : DifferentiableAt ℝ (fun v : E => bump (v 1)) u :=
    (hb.comp (proj 1).contDiff).differentiable (by simp) u
  have hC : DifferentiableAt ℝ (fun v : E => shrinkingBump k (v 2)) u :=
    ((smooth_shrinkingBump k).comp (proj 2).contDiff).differentiable (by simp) u
  have hder : HasFDerivAt (test k) _ u :=
    (hA.hasFDerivAt.mul hB.hasFDerivAt).mul hC.hasFDerivAt
  simp only [D, coordDeriv, hder.fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (curvature (u 0) * bump (u 0) * bump (u 1)) *
      coordDeriv 2 (fun v => shrinkingBump k (v 2)) u +
    shrinkingBump k (u 2) * ((curvature (u 0) * bump (u 0)) *
      coordDeriv 2 (fun v => bump (v 1)) u +
      bump (u 1) * coordDeriv 2 (fun v => curvature (v 0) * bump (v 0)) u) = _
  rw [D_coord 2 0 _ u ((smooth_curvature.mul bump.contDiff).differentiable (by simp) _),
    D_coord 2 1 _ u (hb.differentiable (by simp) _),
    D_coord 2 2 _ u ((smooth_shrinkingBump k).differentiable (by simp) _)]
  norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem numerator_eq (k : ℕ) :
    (∫ u in primaryCube, (curvature (u 0) * jump (u 2)) * D 2 (test k) u) =
      (∫ x, curvature x ^ 2 * bump x) * (∫ y, bump y) *
        (∫ z, jump z * deriv (shrinkingBump k) z) := by
  have hsub : tsupport (D 2 (test k)) ⊆ primaryCube :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single (2 : Fin 3) 1)).trans
      (test_support_primary k)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hu (hsub h)), mul_zero])]
  calc
    _ = ∫ u : E, (curvature (u 0) ^ 2 * bump (u 0)) * bump (u 1) *
        (jump (u 2) * deriv (shrinkingBump k) (u 2)) := by
      congr 1
      funext u
      rw [D_test]
      ring
    _ = _ := integral_axes (fun x => curvature x ^ 2 * bump x) bump
      (fun z => jump z * deriv (shrinkingBump k) z)

private theorem shrinkingBump_support (k : ℕ) :
    tsupport (shrinkingBump k) ⊆ Icc (Real.pi - 1) (Real.pi + 1) := by
  refine closure_minimal (fun z hz => ?_) isClosed_Icc
  have h : |z - Real.pi| < 1 :=
    lt_of_not_ge (fun h => (show shrinkingBump k z ≠ 0 from hz) (shrinkingBump_vanish h))
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

private theorem integral_jump_deriv (k : ℕ) :
    (∫ z, jump z * deriv (shrinkingBump k) z) = 1 := by
  have hd : tsupport (deriv (shrinkingBump k)) ⊆ Icc (Real.pi - 1) (Real.pi + 1) :=
    tsupport_deriv_subset.trans (shrinkingBump_support k)
  have hout (z : ℝ) (hz : z ∉ Ioo 0 Real.pi) : jump z * deriv (shrinkingBump k) z = 0 := by
    by_cases hI : z ∈ Icc (Real.pi - 1) (Real.pi + 1)
    · have hz₀ : 0 < z := by linarith [hI.1, Real.pi_gt_three]
      have hzπ : Real.pi ≤ z := le_of_not_gt (fun h => hz ⟨hz₀, h⟩)
      have hn : Real.sin z ≤ 0 := by
        rw [show z = (z - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hzπ)
          (by linarith [hI.2, Real.pi_gt_three]))
      simp [jump, not_lt.mpr hn]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hI (hd h)), mul_zero]
  calc
    _ = ∫ z in Ioo 0 Real.pi, jump z * deriv (shrinkingBump k) z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ = ∫ z in Ioo 0 Real.pi, deriv (shrinkingBump k) z := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z hz
      simp [jump, Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2]
    _ = ∫ z in (0 : ℝ)..Real.pi, deriv (shrinkingBump k) z := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (smooth_shrinkingBump k).differentiable (by simp) x)
        (((smooth_shrinkingBump k).deriv' (n := ∞)).continuous.intervalIntegrable _ _),
        shrinkingBump_at_pi, shrinkingBump_vanish (k := k) (z := 0) (by
          rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]
          linarith [Real.pi_gt_three]), sub_zero]

private theorem numerator_pos :
    0 < (∫ x, curvature x ^ 2 * bump x) * (∫ y, bump y) := by
  have hb : bump Real.pi = 1 := by simpa [shrinkingBump] using shrinkingBump_at_pi 0
  apply mul_pos
  · apply ((smooth_curvature.continuous.pow 2).mul bump.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := Real.pi) bump.hasCompactSupport.mul_left (fun x => mul_nonneg (sq_nonneg _) bump.nonneg)
    change curvature Real.pi ^ 2 * bump Real.pi ≠ 0
    rw [hb, mul_one]
    simp [curvature, Real.cos_pi, (warp_pos Real.pi).ne']
  · exact bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      bump.hasCompactSupport bump.nonneg' (by rw [hb]; norm_num)

private theorem shrinkingBump_sq_tendsto :
    Tendsto (fun k => ∫ z, shrinkingBump k z ^ 2) atTop (𝓝 0) := by
  let s := Icc (Real.pi - 1) (Real.pi + 1)
  have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) s :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hbound (k : ℕ) : ∀ᵐ z ∂volume.restrict s, ‖shrinkingBump k z ^ 2‖ ≤ (1 : ℝ) :=
    Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (abs_of_nonneg bump.nonneg ▸ bump.le_one))
  have hlim : ∀ᵐ z ∂volume.restrict s,
      Tendsto (fun k => shrinkingBump k z ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hne : ∀ᵐ z ∂volume.restrict s, z ≠ Real.pi := (volume.restrict s).ae_ne _
    filter_upwards [hne] with z hz
    simpa using (shrinkingBump_tendsto hz).pow 2
  have ht := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (fun k => ((smooth_shrinkingBump k).continuous.pow 2).aestronglyMeasurable) hdom hbound hlim
  simp only [integral_zero] at ht
  convert ht using 1
  funext k
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (shrinkingBump_support k h)), zero_pow (by decide)])).symm

private theorem denominator_tendsto :
    Tendsto (fun k => ∫ u in primaryCube, (curvature (u 0) * test k u) ^ 2) atTop (𝓝 0) := by
  have h (k : ℕ) :
      (∫ u in primaryCube, (curvature (u 0) * test k u) ^ 2) =
        ((∫ x, (curvature x ^ 2 * bump x) ^ 2) * (∫ y, bump y ^ 2)) *
          (∫ z, shrinkingBump k z ^ 2) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hu (test_support_primary k h)),
        mul_zero, zero_pow (by decide)])]
    calc
      _ = ∫ u : E, (curvature (u 0) ^ 2 * bump (u 0)) ^ 2 * bump (u 1) ^ 2 *
          shrinkingBump k (u 2) ^ 2 := by
        congr 1
        funext u
        unfold test
        ring
      _ = _ := integral_axes (fun x => (curvature x ^ 2 * bump x) ^ 2)
        (fun y => bump y ^ 2) (fun z => shrinkingBump k z ^ 2)
  simpa only [h, mul_zero] using shrinkingBump_sq_tendsto.const_mul
    ((∫ x, (curvature x ^ 2 * bump x) ^ 2) * (∫ y, bump y ^ 2))

private theorem no_uniform_test_bound (C : ℝ)
    (h : ∀ k : ℕ,
      |∫ u in primaryCube, (curvature (u 0) * jump (u 2)) * D 2 (test k) u| ≤
        Real.sqrt C * Real.sqrt (∫ u in primaryCube, (curvature (u 0) * test k u) ^ 2)) :
    False := by
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp denominator_tendsto).const_mul
    (Real.sqrt C)
  simp only [Real.sqrt_zero, mul_zero, Function.comp_def] at hlim
  have hn := numerator_pos
  have hbad : (∫ x, curvature x ^ 2 * bump x) * (∫ y, bump y) ≤ 0 := by
    apply ge_of_tendsto' hlim
    intro k
    simpa only [numerator_eq, integral_jump_deriv, mul_one, abs_of_pos hn] using h k
  exact hn.not_ge hbad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423095.main) := by
  intro h
  obtain ⟨m, centers, hfirst, hcover⟩ := torus_cover
  obtain ⟨B, hB, hBc, hclose⟩ := h (n := 3) Torus torusMetric centers hcover
    input smooth_input (exterior_input_cauchy centers)
  obtain ⟨C, hC, hCb⟩ := lifted_l2_bounded centers hfirst B hB hBc 2 0
  have hs : MeasurableSet primaryCube := measurable_cube measurableSet_Ioo
  have hL {f : E → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict primaryCube) :=
    smooth_memLp_on hs compact_largeCube primary_subset_large hf
  let A (k : ℕ) : type_of% (B k) := input k
  let F := fun k => extComponent (B k) 0 1 1
  let G := fun k => extComponent (B k) 1 2 1
  let H := fun k => extComponent (B k) 0 2 1
  let J := fun k => extComponent (B k) 0 2 0
  let U := fun k => lifted (B k) 2 0
  let f : E → ℝ := fun u => curvature (u 0) * jump (u 2)
  have hF₀ (k : ℕ) (u : E) : extComponent (A k) 0 1 1 u =
      curvature (u 0) * approx k (u 2) := by
    simp [A, extComponent_input]
  have hl := exterior_close_component centers hfirst B hB hclose
  have hF : Tendsto (fun k => ∫ u in primaryCube, (F k u - f u) ^ 2) atTop (𝓝 0) := by
    have hlim := ((hl 0 1 1).const_mul (2 : ℝ)).add (approx_curvature_l2.const_mul (2 : ℝ))
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hlim
    have hm₁ := hL (smooth_extComponent (B k) (hB k) 0 1 1).continuous
    have hm₂ := hL (smooth_extComponent (A k) (smooth_input k) 0 1 1).continuous
    have hsq := integral_sq_add_le (hm₁.sub hm₂) (hm₂.sub target_memLp)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at hsq
    have heq : (∫ u in primaryCube, (extComponent (A k) 0 1 1 u - f u) ^ 2) =
        ∫ u in primaryCube, (curvature (u 0) * approx k (u 2) - f u) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by dsimp only; rw [hF₀])
    rw [heq] at hsq
    exact hsq
  have hz (i j a : Fin 3) (hin : ∀ k u, extComponent (A k) i j a u = 0) :
      Tendsto (fun k => ∫ u in primaryCube, extComponent (B k) i j a u ^ 2) atTop (𝓝 0) := by
    convert hl i j a using 1
    funext k
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by dsimp only; rw [hin, sub_zero])
  have hz₀ : (0 : Fin 3) ≠ 1 := by decide
  have hz₁ : (1 : Fin 3) ≠ 0 := by decide
  have hz₂ : (2 : Fin 3) ≠ 1 := by decide
  have hG := hz 1 2 1 (fun k u => by simp [A, extComponent_input, hz₁])
  have hH := hz 0 2 1 (fun k u => by simp [A, extComponent_input, hz₀, hz₂])
  have hJ := hz 0 2 0 (fun k u => by simp [A, extComponent_input, hz₀, hz₂])
  apply no_uniform_test_bound C
  intro k
  exact curvature_test_bound hs compact_largeCube primary_subset_large _
    _ (smooth_slope.comp (proj 0).contDiff) (smooth_curvature.comp (proj 0).contDiff)
    F G H J U f C
    (fun k => smooth_extComponent (B k) (hB k) 0 1 1)
    (fun k => smooth_extComponent (B k) (hB k) 1 2 1)
    (fun k => smooth_extComponent (B k) (hB k) 0 2 1)
    (fun k => smooth_extComponent (B k) (hB k) 0 2 0)
    (fun k => (smooth_iff_lifted _).1 (hB k) 2 0)
    target_memLp hC (fun k u _ => lifted_curvature_identity (B k) (hB k) u)
    hF hG hH hJ hCb (smooth_test k) (test_support_primary k) (test_compact k)

end
