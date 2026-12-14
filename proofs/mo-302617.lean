import OMAStatements.S_mo_302617

namespace OMA.S_mo_302617.Proof

open scoped BigOperators ContDiff Manifold Topology ComplexOrder Matrix
open Set Filter

noncomputable section

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

private abbrev chart (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (x : M) := chartAt (Coordinates n) x

private def overlap (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (x y : M) :=
  ((chart n x).symm ≫ₕ chart n y).source

private lemma overlap_open (x y : M) : IsOpen (overlap n x y) :=
  ((chart n x).symm ≫ₕ chart n y).open_source

private lemma overlap_mem {x y p : M}
    (hx : p ∈ (chart n x).source) (hy : p ∈ (chart n y).source) :
    chart n x p ∈ overlap n x y :=
  ⟨(chart n x).map_source hx, by
    change (chart n x).symm (chart n x p) ∈ (chart n y).source
    rwa [(chart n x).left_inv hx]⟩

private lemma change_at {x y p : M} (hx : p ∈ (chart n x).source) :
    change x y (chart n x p) = chart n y p := by
  simp only [change, Function.comp_apply, (chart n x).left_inv hx]

section Holomorphic

variable [IsManifold (𝓘(ℂ, Coordinates n)) ω M]

private lemma change_smooth (x y : M) : ContDiffOn ℂ ω (change x y) (overlap n x y) := by
  have hx := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates n)) (n := ω) x
  have hy := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates n)) (n := ω) y
  simpa [contDiffPregroupoid, change, overlap] using
    (IsManifold.compatible_of_mem_maximalAtlas hx hy).1

private lemma change_diff {x y p : M}
    (hx : p ∈ (chart n x).source) (hy : p ∈ (chart n y).source) :
    DifferentiableAt ℂ (change x y) (chart n x p) :=
  ((change_smooth x y).differentiableOn (by simp) _ (overlap_mem hx hy)).differentiableAt
    ((overlap_open x y).mem_nhds (overlap_mem hx hy))

private lemma change_deriv_comp {x y t p : M}
    (hx : p ∈ (chart n x).source) (hy : p ∈ (chart n y).source)
    (ht : p ∈ (chart n t).source) :
    fderiv ℂ (change x t) (chart n x p) =
      (fderiv ℂ (change y t) (chart n y p)).comp (fderiv ℂ (change x y) (chart n x p)) := by
  have he : change x t =ᶠ[𝓝 (chart n x p)] change y t ∘ change x y := by
    filter_upwards [(overlap_open x y).mem_nhds (overlap_mem hx hy)] with q hq
    have hq' : (chart n x).symm q ∈ (chart n y).source := hq.2
    simp only [change, Function.comp_apply, (chart n y).left_inv hq']
  rw [he.fderiv_eq]
  have hd : DifferentiableAt ℂ (change y t) (change x y (chart n x p)) := by
    rw [change_at hx]
    exact change_diff hy ht
  simpa only [change_at hx] using fderiv_comp (chart n x p) hd (change_diff hx hy)

end Holomorphic

private lemma change_deriv_self {x p : M} (hx : p ∈ (chart n x).source) :
    fderiv ℂ (change x x) (chart n x p) = ContinuousLinearMap.id ℂ (Coordinates n) := by
  have he : change x x =ᶠ[𝓝 (chart n x p)] id := by
    filter_upwards [(chart n x).open_target.mem_nhds ((chart n x).map_source hx)] with q hq
    simp only [change, Function.comp_apply, id_eq, (chart n x).right_inv hq]
  rw [he.fderiv_eq, fderiv_id]

private lemma jac_eq (x y : M) (z : Coordinates n) :
    jacobian x y z = (fderiv ℂ (change x y) z).toLinearMap.toMatrix' := by
  ext i j
  simp [jacobian, LinearMap.toMatrix'_apply]

private lemma jac_comp [IsManifold (𝓘(ℂ, Coordinates n)) ω M] {x y t p : M}
    (hx : p ∈ (chart n x).source) (hy : p ∈ (chart n y).source)
    (ht : p ∈ (chart n t).source) :
    jacobian x t (chart n x p) =
      jacobian y t (chart n y p) * jacobian x y (chart n x p) := by
  simp only [jac_eq, change_deriv_comp hx hy ht]
  exact LinearMap.toMatrix'_comp _ _

private lemma jac_det_ne [IsManifold (𝓘(ℂ, Coordinates n)) ω M] {x y p : M}
    (hx : p ∈ (chart n x).source) (hy : p ∈ (chart n y).source) :
    (jacobian x y (chart n x p)).det ≠ 0 := by
  have h := jac_comp hx hy hx
  have hs : jacobian x x (chart n x p) = 1 := by
    rw [jac_eq, change_deriv_self hx]
    exact LinearMap.toMatrix'_id
  rw [hs] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_one, Matrix.det_mul] at hd
  exact right_ne_zero_of_mul_eq_one hd.symm

private lemma matrix_det_smooth {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Set E} {k : WithTop ℕ∞}
    {A : E → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, ContDiffOn 𝕜 k (fun q => A q i j) s) :
    ContDiffOn 𝕜 k (fun q => (A q).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)

private lemma jac_det_smooth [IsManifold (𝓘(ℂ, Coordinates n)) ω M] (x y : M) :
    ContDiffOn ℂ ω (fun z => (jacobian x y z).det) (overlap n x y) := by
  apply matrix_det_smooth
  intro i j
  have hd : ContDiffOn ℂ ω (fderiv ℂ (change x y)) (overlap n x y) :=
    (change_smooth x y).fderiv_of_isOpen (overlap_open x y) le_top
  exact (ContinuousLinearMap.proj i).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℂ (Coordinates n) (Pi.single j 1)).contDiff.comp_contDiffOn hd)

private lemma det_pos (h : KahlerMetric n M) (x : M)
    {z : Coordinates n} (hz : z ∈ (chart n x).target) : 0 < (h.matrix x z).det.re := by
  have hp : (h.matrix x z).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (h.hermitian x z hz)
    intro v hv
    have hv' : star v ≠ 0 := by simpa using hv
    have hval : dotProduct (star v) ((h.matrix x z).mulVec v) =
        hermitianValue (h.matrix x z) (star v) (star v) := by
      simp only [hermitianValue, dotProduct, Matrix.mulVec, Pi.star_apply, star_star,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hval, Complex.lt_def]
    refine ⟨h.positive x z hz (star v) hv', ?_⟩
    rw [← hval]
    simpa using ((h.hermitian x z hz).im_star_dotProduct_mulVec_self v).symm
  exact (Complex.lt_def.mp hp.det_pos).1

private def logDet (h : KahlerMetric n M) (x : M) (z : Coordinates n) : ℝ :=
  Real.log (h.matrix x z).det.re

private lemma logDet_smooth (h : KahlerMetric n M) (x : M) :
    ContDiffOn ℝ ∞ (logDet h x) (chart n x).target :=
  (Complex.reCLM.contDiff.comp_contDiffOn (matrix_det_smooth (h.smooth x))).log
    (fun _ hz => (det_pos h x hz).ne')

section Cover

variable {r : ℕ}

private lemma chart_image_open (U : CoordinateCover n M r) (j : Fin r)
    {s : Set M} (hs : IsOpen s) (hsub : s ⊆ U.domain j) : IsOpen (inChart U j s) :=
  ((chart n (U.center j)).isOpen_image_iff_of_subset_source
    (hsub.trans (U.subordinate j))).2 hs

variable [IsManifold (𝓘(ℂ, Coordinates n)) ω M]

private lemma transition_smooth (U : CoordinateCover n M r) (i j : Fin r) :
    ContDiffOn ℂ ω (tangentDetTransition U i j) (inChart U j (U.domain i ∩ U.domain j)) :=
  (jac_det_smooth (U.center j) (U.center i)).mono (by
    rintro z ⟨p, hp, rfl⟩
    exact overlap_mem (U.subordinate j hp.2) (U.subordinate i hp.1))

private lemma finite_cover_with_branches [T2Space M] [CompactSpace M] :
    ∃ (r : ℕ) (U : CoordinateCover n M r)
      (w : Fin r → Fin r → ℂ), (∀ i j, w i j ≠ 0) ∧
        ∀ i j z, z ∈ inChart U j (U.domain i ∩ U.domain j) →
          tangentDetTransition U i j z / w i j ∈ Complex.slitPlane := by
  classical
  have hex (p : M) : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ closure V ⊆ (chart n p).source := by
    obtain ⟨V, hVo, hpV, hVc⟩ := isCompact_singleton.exists_isOpen_closure_subset
      ((chart n p).open_source.mem_nhdsSet.2 (singleton_subset_iff.2 (mem_chart_source _ p)))
    exact ⟨V, hVo, singleton_subset_iff.1 hpV, hVc⟩
  choose V hVo hVp hVc using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun p _ => mem_iUnion.2 ⟨p, hVp p⟩)
  have hc (p : M) : ∃ a : ↥s, p ∈ V a := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hs (mem_univ p))
    obtain ⟨has, hp⟩ := mem_iUnion.1 ha
    exact ⟨⟨a, has⟩, hp⟩
  choose a ha using hc
  let g (i j : ↥s) (p : M) := (jacobian (j : M) (i : M) (chart n (j : M) p)).det
  have gne (i j : ↥s) {p : M} (hi : p ∈ closure (V i)) (hj : p ∈ closure (V j)) :
      g i j p ≠ 0 := jac_det_ne (hVc j hj) (hVc i hi)
  let N (p : M) (ij : ↥s × ↥s) : Set M :=
    if p ∈ closure (V ij.1) ∩ closure (V ij.2) then
      ((chart n (ij.1 : M)).source ∩ (chart n (ij.2 : M)).source) ∩
        {q | g ij.1 ij.2 q / g ij.1 ij.2 p ∈ Complex.slitPlane}
    else (closure (V ij.1) ∩ closure (V ij.2))ᶜ
  have Nopen (p : M) (ij : ↥s × ↥s) : IsOpen (N p ij) := by
    rcases ij with ⟨i, j⟩
    by_cases hp : p ∈ closure (V i) ∩ closure (V j)
    · simp only [N, hp, if_true]
      let S := (chart n (i : M)).source ∩ (chart n (j : M)).source
      have hS : IsOpen S := (chart n (i : M)).open_source.inter (chart n (j : M)).open_source
      have hg : ContinuousOn (fun q => g i j q / g i j p) S := by
        apply ContinuousOn.div_const
        exact (jac_det_smooth (j : M) (i : M)).continuousOn.comp
          ((chart n (j : M)).continuousOn.mono inter_subset_right)
          (fun q hq => overlap_mem hq.2 hq.1)
      exact hg.isOpen_inter_preimage hS Complex.isOpen_slitPlane
    · simp only [N, hp, if_false]
      exact (isClosed_closure.inter isClosed_closure).isOpen_compl
  have Nmem (p : M) (ij : ↥s × ↥s) : p ∈ N p ij := by
    by_cases hp : p ∈ closure (V ij.1) ∩ closure (V ij.2)
    · simp only [N, hp, if_true]
      refine ⟨⟨hVc _ hp.1, hVc _ hp.2⟩, ?_⟩
      change g ij.1 ij.2 p / g ij.1 ij.2 p ∈ Complex.slitPlane
      rw [div_self (gne _ _ hp.1 hp.2)]
      exact Complex.one_mem_slitPlane
    · simpa only [N, hp, if_false, mem_compl_iff] using hp
  let W (p : M) := V (a p) ∩ ⋂ ij, N p ij
  have Wo (p : M) : IsOpen (W p) :=
    (hVo _).inter (isOpen_iInter_of_finite (Nopen p))
  have Wp (p : M) : p ∈ W p := ⟨ha p, mem_iInter.2 (Nmem p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W Wo
    (fun p _ => mem_iUnion.2 ⟨p, Wp p⟩)
  let p (i : Fin t.card) : M := t.equivFin.symm i
  let U : CoordinateCover n M t.card :=
    { domain := fun i => W (p i)
      isOpen := fun i => Wo (p i)
      covers := fun q => by
        obtain ⟨x, hx⟩ := mem_iUnion.1 (ht (mem_univ q))
        obtain ⟨hxt, hq⟩ := mem_iUnion.1 hx
        refine ⟨t.equivFin ⟨x, hxt⟩, ?_⟩
        simpa [p] using hq
      center := fun i => a (p i)
      subordinate := fun i q hq => hVc _ (subset_closure hq.1) }
  let w (i j : Fin t.card) : ℂ :=
    if p j ∈ closure (V (a (p i))) ∩ closure (V (a (p j))) then
      g (a (p i)) (a (p j)) (p j)
    else 1
  refine ⟨_, U, w, ?_, ?_⟩
  · intro i j
    dsimp only [w]
    split_ifs with hp
    · exact gne _ _ hp.1 hp.2
    · exact one_ne_zero
  · rintro i j z ⟨q, ⟨hqi, hqj⟩, rfl⟩
    have hqK : q ∈ closure (V (a (p i))) ∩ closure (V (a (p j))) :=
      ⟨subset_closure hqi.1, subset_closure hqj.1⟩
    have hqN := mem_iInter.1 hqj.2 (a (p i), a (p j))
    have hp : p j ∈ closure (V (a (p i))) ∩ closure (V (a (p j))) := by
      by_contra hn
      simp only [N, hn, if_false] at hqN
      exact hqN hqK
    simp only [N, hp, if_true] at hqN
    change g (a (p i)) (a (p j)) q / w i j ∈ Complex.slitPlane
    simpa only [w, hp, if_true, mem_ofPred_eq] using hqN.2

end Cover

section Cocycle

variable {r : ℕ} [IsManifold (𝓘(ℂ, Coordinates n)) ω M]

private def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private lemma period_ne : period ≠ 0 := by
  simp [period, Real.pi_ne_zero, Complex.I_ne_zero]

private lemma transition_ne (U : CoordinateCover n M r) (i j : Fin r) {p : M}
    (hi : p ∈ U.domain i) (hj : p ∈ U.domain j) :
    tangentDetTransition U i j (coordinate U j p) ≠ 0 :=
  jac_det_ne (U.subordinate j hj) (U.subordinate i hi)

private lemma build_cocycle (U : CoordinateCover n M r) (w : Fin r → Fin r → ℂ)
    (hw : ∀ i j, w i j ≠ 0)
    (hslit : ∀ i j z, z ∈ inChart U j (U.domain i ∩ U.domain j) →
      tangentDetTransition U i j z / w i j ∈ Complex.slitPlane) :
    Nonempty (ExponentialCocycle U) := by
  classical
  let L (i j : Fin r) (z : Coordinates n) :=
    (Complex.log (w i j) + Complex.log (tangentDetTransition U i j z / w i j)) / period
  have hL (i j : Fin r) : ContDiffOn ℂ ω (L i j) (inChart U j (U.domain i ∩ U.domain j)) := by
    have hl : ContDiffOn ℂ ω Complex.log Complex.slitPlane :=
      AnalyticOnNhd.contDiffOn_of_completeSpace (fun _ hz => analyticAt_clog hz)
    exact (contDiffOn_const.add
      (hl.comp ((transition_smooth U i j).div_const _) (hslit i j))).div_const _
  have hE (i j : Fin r) (p : M) (hi : p ∈ U.domain i) (hj : p ∈ U.domain j) :
      Complex.exp (period * L i j (coordinate U j p)) =
        tangentDetTransition U i j (coordinate U j p) := by
    dsimp only [L]
    rw [mul_div_cancel₀ _ period_ne, Complex.exp_add, Complex.exp_log (hw i j),
      Complex.exp_log (div_ne_zero (transition_ne U i j hi hj) (hw i j)),
      mul_div_cancel₀ _ (hw i j)]
  let F (i j k : Fin r) (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)) :=
    L j k (coordinate U k p.val) - L i k (coordinate U k p.val) + L i j (coordinate U j p.val)
  have hF (i j k : Fin r) (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)) :
      ∃ m : ℤ, (m : ℂ) = F i j k p := by
    rcases p with ⟨p, ⟨hi, hj⟩, hk⟩
    have hc : tangentDetTransition U i k (coordinate U k p) =
        tangentDetTransition U i j (coordinate U j p) *
          tangentDetTransition U j k (coordinate U k p) := by
      exact (congrArg Matrix.det
        (jac_comp (U.subordinate k hk) (U.subordinate j hj) (U.subordinate i hi))).trans
        (Matrix.det_mul _ _)
    have he : Complex.exp (period * F i j k ⟨p, ⟨hi, hj⟩, hk⟩) = 1 := by
      dsimp only [F]
      rw [mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
        hE j k p hj hk, hE i k p hi hk, hE i j p hi hj, ← mul_div_right_comm,
        mul_comm (tangentDetTransition U j k (coordinate U k p)), ← hc,
        div_self (transition_ne U i k hi hk)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 he
    exact ⟨m, (mul_left_cancel₀ period_ne (hm.trans (mul_comm _ _))).symm⟩
  let B (i j k : Fin r) (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)) := (hF i j k p).choose
  have hB (i j k : Fin r) (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)) :
      (B i j k p : ℂ) = F i j k p := (hF i j k p).choose_spec
  refine ⟨⟨L, hL, hE, fun i j k => ⟨B i j k, ?_⟩, hB⟩⟩
  apply (IsLocallyConstant.iff_continuous _).2
  rw [← Complex.isometry_intCast.comp_continuous_iff]
  change Continuous (fun p => (B i j k p : ℂ))
  simp only [hB]
  have hcont {S : Set M} (i j : Fin r) (hi : S ⊆ U.domain i) (hj : S ⊆ U.domain j) :
      Continuous (fun p : S => L i j (coordinate U j p.val)) :=
    (hL i j).continuousOn.comp_continuous
      ((chart n (U.center j)).continuousOn.comp_continuous continuous_subtype_val
        (fun p => U.subordinate j (hj p.2)))
      (fun p => ⟨p.val, ⟨hi p.2, hj p.2⟩, rfl⟩)
  exact ((hcont j k (fun _ hp => hp.1.2) (fun _ hp => hp.2)).sub
    (hcont i k (fun _ hp => hp.1.1) (fun _ hp => hp.2))).add
    (hcont i j (fun _ hp => hp.1.1) (fun _ hp => hp.1.2))

end Cocycle

section Metric

private lemma metric_det_change (h : KahlerMetric n M) {x y p : M}
    (hx : p ∈ (chart n x).source) (hy : p ∈ (chart n y).source) :
    (h.matrix x (chart n x p)).det.re =
      ‖(jacobian x y (chart n x p)).det‖ ^ 2 * (h.matrix y (chart n y p)).det.re := by
  let J := jacobian x y (chart n x p)
  let H := h.matrix y (chart n y p)
  have he : h.matrix x (chart n x p) = Jᵀ * H * J.map star := by
    ext i j
    have hc := h.compatible x y p hx hy (Pi.single i 1) (Pi.single j 1)
    change hermitianValue (h.matrix x (chart n x p)) (Pi.single i 1) (Pi.single j 1) =
      hermitianValue H (fun k => J k i) (fun k => J k j) at hc
    have hs (A : Matrix (Fin n) (Fin n) ℂ) :
        hermitianValue A (Pi.single i 1) (Pi.single j 1) = A i j := by
      simp [hermitianValue, Pi.single_apply, apply_ite]
    rw [hs] at hc
    rw [hc]
    simp only [hermitianValue, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hd := congrArg Matrix.det he
  have hstar : (J.map star).det = star J.det :=
    (RingHom.map_det (starRingEnd ℂ) J).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hstar, mul_right_comm] at hd
  change (h.matrix x (chart n x p)).det = J.det * (starRingEnd ℂ) J.det * H.det at hd
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hd
  simpa only [← Complex.ofReal_pow, Complex.re_ofReal_mul] using congrArg Complex.re hd

private lemma norm_exp_period (ℓ : ℂ) :
    ‖Complex.exp (period * ℓ)‖ ^ 2 = Real.exp (-4 * Real.pi * ℓ.im) := by
  have he : (period * ℓ).re = -2 * Real.pi * ℓ.im := by
    simp [period, Complex.mul_re, Complex.mul_im]
  rw [Complex.norm_exp, he, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {r : ℕ}

private lemma chart_log_change (h : KahlerMetric n M) (U : CoordinateCover n M r)
    (c : ExponentialCocycle U) (i j : Fin r) :
    EqOn (logDet h (U.center j))
      (fun z => -4 * Real.pi * (c.lift i j z).im +
        logDet h (U.center i) (change (U.center j) (U.center i) z))
      (inChart U j (U.domain i ∩ U.domain j)) := by
  rintro z ⟨p, ⟨hi, hj⟩, rfl⟩
  have hx := U.subordinate j hj
  have hy := U.subordinate i hi
  have hnorm := norm_exp_period (c.lift i j (coordinate U j p))
  change ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    c.lift i j (coordinate U j p))‖ ^ 2 = _ at hnorm
  rw [c.exp_lift i j p hi hj] at hnorm
  change ‖(jacobian (U.center j) (U.center i) (chart n (U.center j) p)).det‖ ^ 2 = _ at hnorm
  simp only [logDet, metric_det_change h hx hy, change_at hx, hnorm]
  rw [Real.log_mul (Real.exp_pos _).ne'
    (det_pos h _ ((chart n (U.center i)).map_source hy)).ne', Real.log_exp]
  rfl

private def alpha (h : KahlerMetric n M) (x : M) (z : Coordinates n) :
    Coordinates n →L[ℝ] ℝ :=
  (fderiv ℝ (logDet h x) z).comp (complexStructure n)

private lemma alpha_smooth (h : KahlerMetric n M) (x : M) :
    ContDiffOn ℝ ∞ (alpha h x) (chart n x).target := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (logDet h x)) (chart n x).target :=
    (logDet_smooth h x).fderiv_of_isOpen (chart n x).open_target (by simp)
  let C := (ContinuousLinearMap.compL ℝ (Coordinates n) (Coordinates n) ℝ).flip
    (complexStructure n)
  exact C.contDiff.comp_contDiffOn hd

private def primitive (h : KahlerMetric n M) (x : M) (z : Coordinates n) :
    Coordinates n →L[ℝ] ℝ :=
  (1 / (4 * Real.pi)) • alpha h x z

private lemma primitive_ext (h : KahlerMetric n M) (x : M) {z : Coordinates n}
    (hz : z ∈ (chart n x).target) (v w : Coordinates n) :
    exteriorOne (primitive h x) z v w = ricciForm h x z v w / (2 * Real.pi) := by
  have hd (u : Coordinates n) : DifferentiableAt ℝ (fun q => alpha h x q u) z := by
    have hcd := (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp_contDiffOn (alpha_smooth h x)
    exact (hcd.differentiableOn (by simp) _ hz).differentiableAt
      ((chart n x).open_target.mem_nhds hz)
  have hfd (u : Coordinates n) : fderiv ℝ (fun q => primitive h x q u) z =
      (1 / (4 * Real.pi)) • fderiv ℝ (fun q => alpha h x q u) z :=
    fderiv_const_mul (hd u) _
  change exteriorOne (primitive h x) z v w = (exteriorOne (alpha h x) z v w / 2) / _
  simp only [exteriorOne, hfd, smul_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

end Metric

section Representation

variable {r : ℕ} [IsManifold (𝓘(ℂ, Coordinates n)) ω M]

private lemma primitive_overlap (h : KahlerMetric n M) (U : CoordinateCover n M r)
    (c : ExponentialCocycle U) (i j : Fin r) (p : M)
    (hi : p ∈ U.domain i) (hj : p ∈ U.domain j) (v : Coordinates n) :
    primitive h (U.center j) (coordinate U j p) v -
      primitive h (U.center i) (coordinate U i p)
        (fderiv ℂ (change (U.center j) (U.center i)) (coordinate U j p) v) =
      fderiv ℝ (fun q => -(c.lift i j q).re) (coordinate U j p) v := by
  let x := U.center j
  let y := U.center i
  let z := coordinate U j p
  let T := change (n := n) x y
  let L := c.lift i j
  let D := fderiv ℂ T z
  let E := fderiv ℂ L z
  have hx := U.subordinate j hj
  have hy := U.subordinate i hi
  have hT : T z = coordinate U i p := change_at hx
  have hmem : inChart U j (U.domain i ∩ U.domain j) ∈ 𝓝 z :=
    (chart_image_open U j ((U.isOpen i).inter (U.isOpen j)) inter_subset_right).mem_nhds
      ⟨p, ⟨hi, hj⟩, rfl⟩
  have hL : HasFDerivAt L E z := by
    have hl := (c.holomorphic i j).differentiableOn (by simp) z ⟨p, ⟨hi, hj⟩, rfl⟩
    exact (hl.differentiableAt hmem).hasFDerivAt
  have hlog : HasFDerivAt (logDet h y) (fderiv ℝ (logDet h y) (T z)) (T z) := by
    have hm : T z ∈ (chart n y).target := hT ▸ (chart n y).map_source hy
    exact (((logDet_smooth h y).differentiableOn (by simp) _ hm).differentiableAt
      ((chart n y).open_target.mem_nhds hm)).hasFDerivAt
  have hrL := hL.restrictScalars ℝ
  have hrT : HasFDerivAt T (D.restrictScalars ℝ) z :=
    (change_diff hx hy).hasFDerivAt.restrictScalars ℝ
  have him := (Complex.imCLM.hasFDerivAt.comp z hrL).const_mul (-4 * Real.pi)
  have he := (him.add (hlog.comp z hrT)).fderiv
  have hev : logDet h x =ᶠ[𝓝 z]
      fun q => -4 * Real.pi * (L q).im + logDet h y (T q) :=
    mem_of_superset hmem (chart_log_change h U c i j)
  have hd : fderiv ℝ (logDet h x) z =
      (-4 * Real.pi) • (Complex.imCLM.comp (E.restrictScalars ℝ)) +
        (fderiv ℝ (logDet h y) (T z)).comp (D.restrictScalars ℝ) :=
    hev.fderiv_eq.trans he
  have hb : fderiv ℝ (fun q => -(L q).re) z =
      -(Complex.reCLM.comp (E.restrictScalars ℝ)) :=
    (Complex.reCLM.hasFDerivAt.comp z hrL).neg.fderiv
  have hE : (E (complexStructure n v)).im = (E v).re := by
    change (E (Complex.I • v)).im = _
    rw [map_smul]
    simp [smul_eq_mul, Complex.mul_im]
  have hD : D (complexStructure n v) = complexStructure n (D v) := by
    change D (Complex.I • v) = Complex.I • D v
    rw [map_smul]
  change (1 / (4 * Real.pi)) * fderiv ℝ (logDet h x) z (complexStructure n v) -
    (1 / (4 * Real.pi)) *
      fderiv ℝ (logDet h y) (coordinate U i p) (complexStructure n (D v)) =
    fderiv ℝ (fun q => -(L q).re) z v
  rw [hd, hb]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.imCLM_apply, Complex.reCLM_apply, neg_apply, hE, hD, hT]
  field_simp [Real.pi_ne_zero]
  ring

private lemma represents (h : KahlerMetric n M) (U : CoordinateCover n M r)
    (c : ExponentialCocycle U) : RepresentsRicciClass h U c := by
  refine ⟨fun i => primitive h (U.center i), fun i j q => -(c.lift i j q).re,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((alpha_smooth h (U.center i)).const_smul (1 / (4 * Real.pi))).mono (by
      rintro z ⟨p, hp, rfl⟩
      exact (chart n (U.center i)).map_source (U.subordinate i hp))
  · intro i j
    exact (-Complex.reCLM).contDiff.comp_contDiffOn
      (((c.holomorphic i j).restrict_scalars ℝ).of_le le_top)
  · intro i p hp v w
    exact primitive_ext h (U.center i)
      ((chart n (U.center i)).map_source (U.subordinate i hp)) v w
  · exact primitive_overlap h U c
  · intro i j k p
    have hr := congrArg Complex.re (c.coboundary_lift i j k p)
    simp only [Complex.intCast_re, Complex.add_re, Complex.sub_re] at hr
    linarith

end Representation

end

end OMA.S_mo_302617.Proof

open OMA.S_mo_302617.Proof

theorem OMA.solution : type_of% @OMA.S_mo_302617.main := by
  intro n M _ _ _ _ _ h
  obtain ⟨r, U, w, hw, hs⟩ := finite_cover_with_branches (n := n) (M := M)
  obtain ⟨c⟩ := build_cocycle U w hw hs
  exact ⟨r, U, c, represents h U c⟩
