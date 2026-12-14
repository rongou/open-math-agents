import OMAStatements.S_mo_352189

-- Crux. For every n : ℕ, every open subset W of EuclideanSpace ℝ (Fin n),
-- every smooth diffeomorphism f from EuclideanSpace ℝ (Fin n) onto W, and
-- every r : ℝ, there exists a smooth global diffeomorphism e of
-- EuclideanSpace ℝ (Fin n) such that for every x : EuclideanSpace ℝ (Fin n)
-- with ‖x‖ ≤ r, e x = (f x : EuclideanSpace ℝ (Fin n)).

open Set Metric Filter Topology TopologicalSpace Function
open scoped Manifold ContDiff NNReal

noncomputable section

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [HasContDiffBump E]

private abbrev SmoothEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Diffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) E E ∞

-- A smooth perturbation of the identity with uniformly small derivative has a smooth inverse.
private theorem perturb {p : E → E} (hp : ContDiff ℝ ∞ p)
    (hb : ∀ x, ‖fderiv ℝ p x‖ ≤ 1 / 2) :
    ∃ e : SmoothEquiv E, ∀ x, e x = x + p x := by
  let c : ℝ≥0 := 1 / 2
  let l := ContinuousLinearEquiv.refl ℝ E
  let g : E → E := fun x => x + p x
  have hLip : LipschitzWith c p :=
    lipschitzWith_of_nnnorm_fderiv_le (hp.differentiable (by simp)) (fun x => hb x)
  have ha : ApproximatesLinearOn g (l : E →L[ℝ] E) univ c := by
    apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr
    have he : g - ⇑(l : E →L[ℝ] E) = p := by
      funext x
      change x + p x - x = p x
      abel
    rw [he]
    exact hLip.lipschitzOnWith
  have hc : Subsingleton E ∨ c < ‖(l.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hs | hs
    · exact Or.inl hs
    · right
      change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      norm_num [c, ContinuousLinearMap.nnnorm_id]
  let H := ApproximatesLinearOn.toHomeomorph g (f' := l) ha hc
  have hg : ContDiff ℝ ∞ g := contDiff_id.add hp
  let A (x : E) := ContinuousLinearEquiv.ofUnit
    (Units.oneSub (- fderiv ℝ p x) (by rw [norm_neg]; linarith [hb x]))
  have hA (x : E) : HasFDerivAt g (A x : E →L[ℝ] E) x := by
    have h : (A x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ p x := by
      change 1 - (- fderiv ℝ p x) = 1 + fderiv ℝ p x
      simp
    rw [h]
    exact (hasFDerivAt_id x).add ((hp.differentiable (by simp) x).hasFDerivAt)
  refine ⟨{ toEquiv := H.toEquiv
            contMDiff_toFun := contMDiff_iff_contDiff.mpr hg
            contMDiff_invFun := contMDiff_iff_contDiff.mpr (H.contDiff_symm hA hg) }, ?_⟩
  intro x
  rfl

private theorem compact_derivative_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ B := by
  have hc : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    (hf.continuous_fderiv (by simp)).norm
  obtain ⟨B, hB⟩ := (hs.fderiv (𝕜 := ℝ)).bddAbove_image hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (fderiv ℝ f)
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

-- Iterate a compactly supported diffeomorphism that scales the inner ball by a fixed factor.
private theorem compression {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ e : SmoothEquiv E, (∀ x, x ∉ closedBall (0 : E) (R + 1) → e x = x) ∧
      MapsTo e (closedBall 0 R) (closedBall 0 ε) := by
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let v : E → E := fun x => b x • x
  have hv : ContDiff ℝ ∞ v := b.contDiff.smul contDiff_id
  have hs : HasCompactSupport v := b.hasCompactSupport.smul_right (f' := id)
  obtain ⟨B, hB, hb⟩ := compact_derivative_bound hv hs
  let a : ℝ := 1 / (2 * (B + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  let p : E → E := fun x => (-a) • v x
  have hp : ContDiff ℝ ∞ p := hv.const_smul _
  obtain ⟨e, he⟩ := perturb hp (fun x => by
    change ‖fderiv ℝ ((-a) • v) x‖ ≤ _
    rw [((hv.differentiable (by simp) x).hasFDerivAt.const_smul (-a)).fderiv,
      norm_smul, norm_neg,
      Real.norm_of_nonneg ha.le]
    apply (mul_le_mul_of_nonneg_left (hb x) ha.le).trans
    dsimp [a]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith)
  have he_out (x : E) (hx : x ∉ closedBall (0 : E) (R + 1)) : e x = x := by
    rw [he]
    have hz : b x = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
    simp [p, v, hz]
  have he_in (x : E) (hx : x ∈ closedBall (0 : E) R) : e x = (1 - a) • x := by
    rw [he]
    have ho : b x = 1 := b.one_of_mem_closedBall hx
    simp [p, v, ho, sub_eq_add_neg, add_smul]
  have ha₀ : 0 ≤ 1 - a := by linarith
  have ha₁ : 1 - a < 1 := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 - a)^k * R < ε := by
    have ht : Tendsto (fun k : ℕ => (1 - a)^k * R) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha₀ ha₁).mul_const R
    exact (ht.eventually (gt_mem_nhds hε)).exists
  let d : ℕ → SmoothEquiv E :=
    Nat.rec (Diffeomorph.refl _ _ _) (fun _ d => d.trans e)
  have dout (i : ℕ) (x : E) (hx : x ∉ closedBall (0 : E) (R + 1)) : d i x = x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change e (d i x) = x
      rw [ih, he_out x hx]
  have din (i : ℕ) (x : E) (hx : x ∈ closedBall (0 : E) R) :
      d i x = (1 - a)^i • x ∧ d i x ∈ closedBall (0 : E) R := by
    induction i with
    | zero => exact ⟨by simp [d], hx⟩
    | succ i ih =>
      change e (d i x) = _ ∧ e (d i x) ∈ _
      rw [he_in _ ih.2, ih.1, smul_smul, ← pow_succ']
      refine ⟨rfl, ?_⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha₀ _)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ha₀ ha₁.le) (norm_nonneg _)).trans
        (by simpa using hx)
  refine ⟨d k, dout k, fun x hx => ?_⟩
  rw [(din k x hx).1, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (pow_nonneg ha₀ _)]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (pow_nonneg ha₀ _)).trans hk.le

private def scale (t : ℝ) (ht : t ≠ 0) : SmoothEquiv E where
  toEquiv := (Homeomorph.smulOfNeZero t ht : E ≃ₜ E).toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.const_smul t)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.const_smul t⁻¹)

private def translation (y : E) : SmoothEquiv E where
  toEquiv := Equiv.addLeft y
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)

-- Normalize the derivative at zero, then rescale and cut off the difference from the identity.
private theorem extend_near_zero {f : E → E} {L : E ≃L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hL : HasFDerivAt f (L : E →L[ℝ] E) 0) :
    ∃ (t : ℝ), 0 < t ∧ ∃ d : SmoothEquiv E, EqOn d f (closedBall 0 t) := by
  let q : E → E := fun x => L.symm (f x - f 0) - x
  have hq : ContDiff ℝ ∞ q :=
    (L.symm.contDiff.comp (hf.sub contDiff_const)).sub contDiff_id
  have hq0 : q 0 = 0 := by simp [q]
  have hq' : fderiv ℝ q 0 = 0 := by
    have h := ((L.symm.hasFDerivAt.comp 0 (hL.sub_const (f 0))).sub
      (hasFDerivAt_id (0 : E))).fderiv
    change fderiv ℝ ((⇑L.symm ∘ fun x => f x - f 0) - id) 0 = 0
    rw [h]
    ext x
    simp
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB, hb⟩ := compact_derivative_bound b.contDiff b.hasCompactSupport
  let C : ℝ := 1 / (2 * (1 + 2 * B))
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : ContinuousAt (fderiv ℝ q) 0 := (hq.continuous_fderiv (by simp)).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hd⟩ := hc C hC
  let t : ℝ := δ / 3
  have ht : 0 < t := by dsimp [t]; positivity
  let v : E → E := fun x => t⁻¹ • q (t • x)
  have hv : ContDiff ℝ ∞ v := (hq.comp (contDiff_id.const_smul t)).const_smul t⁻¹
  have hv0 : v 0 = 0 := by simp [v, hq0]
  have hv' (x : E) : fderiv ℝ v x = fderiv ℝ q (t • x) := by
    have h := (((hq.differentiable (by simp) (t • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)).const_smul t⁻¹).fderiv
    change fderiv ℝ (t⁻¹ • (q ∘ fun y => t • y)) x = _
    rw [h]
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  have hsmall (x : E) (hx : x ∈ closedBall (0 : E) 2) : ‖fderiv ℝ v x‖ ≤ C := by
    rw [hv']
    have hm : dist (t • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht.le
      dsimp [t] at *
      linarith
    have h := hd hm
    rw [hq', dist_zero_right] at h
    exact h.le
  have hvle (x : E) (hx : x ∈ closedBall (0 : E) 2) : ‖v x‖ ≤ C * 2 := by
    have hh := (convex_closedBall (0 : E) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hv.differentiable (by simp) y) hsmall
      (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) hx
    rw [hv0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC.le)
  let p : E → E := fun x => b x • v x
  have hp : ContDiff ℝ ∞ p := b.contDiff.smul hv
  obtain ⟨g, hg⟩ := perturb hp (fun x => by
    by_cases hx : x ∈ closedBall (0 : E) 2
    · change ‖fderiv ℝ (fun x => b x • v x) x‖ ≤ _
      rw [fderiv_fun_smul (b.contDiff.differentiable (n := ∞) (by simp) x)
        (hv.differentiable (by simp) x)]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg b.nonneg, ContinuousLinearMap.norm_smulRight_apply]
      have h₁ := mul_le_mul (b.le_one (x := x)) (hsmall x hx) (norm_nonneg _) zero_le_one
      have h₂ := mul_le_mul (hb x) (hvle x hx) (norm_nonneg _) hB
      have hcalc : C + B * (C * 2) = 1 / 2 := by
        have hden : 1 + 2 * B ≠ 0 := by positivity
        dsimp [C]
        field_simp [hden] <;> ring
      linarith
    · have hx' : x ∉ tsupport (b : E → ℝ) := by rwa [b.tsupport_eq]
      have hclosed : IsClosed (tsupport (b : E → ℝ)) := isClosed_tsupport _
      have hz : p =ᶠ[𝓝 x] (0 : E → E) := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hx'] with y hy
        have hy' : y ∉ tsupport (b : E → ℝ) := hy
        simp [p, image_eq_zero_of_notMem_tsupport hy']
      rw [hz.fderiv_eq]
      norm_num)
  let e : SmoothEquiv E :=
    (((scale t ht.ne').symm.trans g).trans (scale t ht.ne')).trans
      (L.toDiffeomorph.trans (translation (f 0)))
  refine ⟨t, ht, e, fun x hx => ?_⟩
  have hx' : t⁻¹ • x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (inv_nonneg.mpr ht.le)).trans
      (by rw [inv_mul_cancel₀ ht.ne'])
  have hone : b (t⁻¹ • x) = 1 := b.one_of_mem_closedBall hx'
  change f 0 + L (t • g (t⁻¹ • x)) = f x
  rw [hg]
  have hscale (y : E) : t • (t⁻¹ • y) = y := by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  simp only [p, hone, one_smul, v, smul_add, hscale]
  have hcancel : x + q x = L.symm (f x - f 0) := by dsimp [q]; abel
  rw [hcancel, L.apply_symm_apply]
  abel

private def extendById (W : Opens E) (g : W → W) (x : E) : E := by
  classical
  exact if hx : x ∈ W then (g ⟨x, hx⟩ : E) else x

private theorem extendById_on (W : Opens E) (g : W → W) (x : W) :
    extendById W g x = g x := by
  simp [extendById, x.property]

private theorem extendById_smooth (W : Opens E) {g : W → W}
    (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ g)
    {K : Set E} (hK : IsClosed K) (hKW : K ⊆ W)
    (hs : ∀ x : W, (x : E) ∉ K → (g x : E) = x) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (extendById W g) := by
  intro x
  by_cases hx : x ∈ W
  · apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : W))).mp
    exact ((contMDiff_subtype_val.comp hg).congr (extendById_on W g)).contMDiffAt
  · have h : extendById W g =ᶠ[𝓝 x] id := by
      filter_upwards [hK.isOpen_compl.mem_nhds (show x ∉ K from fun h => hx (hKW h))] with y hy
      by_cases hy' : y ∈ W
      · rw [show extendById W g y = g ⟨y, hy'⟩ from extendById_on W g ⟨y, hy'⟩]
        exact hs ⟨y, hy'⟩ hy
      · simp [extendById, hy']
    exact contMDiffAt_id.congr_of_eventuallyEq h

-- Conjugation transfers the compression to the open image, where it has compact support.
private theorem conjugate_compression (W : Opens E)
    (f : Diffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) E W ∞)
    (d : SmoothEquiv E) (R : ℝ)
    (hd : ∀ x, x ∉ closedBall (0 : E) R → d x = x) :
    ∃ D : SmoothEquiv E, ∀ x, D (f x) = f (d x) := by
  let g := (f.symm.trans d).trans f
  let F : E → E := fun x => f x
  let K := F '' closedBall 0 R
  have hK : IsClosed K := ((isCompact_closedBall _ _).image
    (continuous_subtype_val.comp f.continuous)).isClosed
  have hKW : K ⊆ W := by rintro y ⟨x, _, rfl⟩; exact (f x).property
  have hd' (x : E) (hx : x ∉ closedBall (0 : E) R) : d.symm x = x := by
    apply d.injective
    change d (d.symm x) = d x
    rw [d.apply_symm_apply, hd x hx]
  have hs (x : W) (hx : (x : E) ∉ K) : f.symm x ∉ closedBall (0 : E) R := by
    intro h
    apply hx
    exact ⟨f.symm x, h, by simp [F]⟩
  have hfwd (x : W) : g x = f (d (f.symm x)) := rfl
  have hbwd (x : W) : g.symm x = f (d.symm (f.symm x)) := rfl
  have hg := extendById_smooth W g.contMDiff hK hKW
    (fun x hx => by rw [hfwd, hd _ (hs x hx), f.apply_symm_apply])
  have hgi := extendById_smooth W g.symm.contMDiff hK hKW
    (fun x hx => by rw [hbwd, hd' _ (hs x hx), f.apply_symm_apply])
  have left (x : E) : extendById W g.symm (extendById W g x) = x := by
    by_cases hx : x ∈ W
    · change extendById W g.symm (extendById W g (⟨x, hx⟩ : W)) = x
      rw [extendById_on, extendById_on, g.symm_apply_apply]
    · simp [extendById, hx]
  have right (x : E) : extendById W g (extendById W g.symm x) = x := by
    by_cases hx : x ∈ W
    · change extendById W g (extendById W g.symm (⟨x, hx⟩ : W)) = x
      rw [extendById_on, extendById_on, g.apply_symm_apply]
    · simp [extendById, hx]
  let D : SmoothEquiv E :=
    { toFun := extendById W g
      invFun := extendById W g.symm
      left_inv := left
      right_inv := right
      contMDiff_toFun := hg
      contMDiff_invFun := hgi }
  refine ⟨D, fun x => ?_⟩
  change extendById W g (f x) = (f (d x) : E)
  rw [extendById_on, hfwd, f.symm_apply_apply]

private theorem extend_ball (W : Opens E)
    (f : Diffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) E W ∞) (R : ℝ) :
    ∃ e : SmoothEquiv E, ∀ x ∈ closedBall (0 : E) R, e x = (f x : E) := by
  classical
  let F : E → E := fun x => f x
  have hF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp f.contMDiff)
  let G' : E → E := fun y => if h : y ∈ W then f.symm ⟨y, h⟩ else 0
  have hG' (y : W) : G' y = f.symm y := by simp [G', y.property]
  have hd : DifferentiableAt ℝ G' (F 0) := by
    have hg : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ G' (F 0) :=
      (contMDiffAt_subtype_iff (x := f 0)).mp (f.symm.contMDiff.congr hG').contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hg).differentiableAt (by simp)
  have hleft : LeftInverse G' F := fun x => by simp [F, hG']
  have hlinear : LeftInverse (fderiv ℝ G' (F 0)) (fderiv ℝ F 0) := by
    have H := (hd.hasFDerivAt.comp 0 ((hF.differentiable (by simp) 0).hasFDerivAt)).fderiv
    have he : G' ∘ F = id := funext hleft
    rw [he, fderiv_id] at H
    intro x
    exact (congrArg (fun A : E →L[ℝ] E => A x) H).symm
  let L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F 0).toLinearMap
    hlinear.injective).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : E →L[ℝ] E) 0 := by
    convert (hF.differentiable (by simp) 0).hasFDerivAt using 1
    ext x
    rfl
  obtain ⟨ε, hε, d, hde⟩ := extend_near_zero hF hL
  have hR : 0 < max R 1 := lt_max_of_lt_right zero_lt_one
  obtain ⟨k, hk, hkR⟩ := compression (E := E) hR hε
  obtain ⟨D, hD⟩ := conjugate_compression W f k (max R 1 + 1) hk
  refine ⟨(k.trans d).trans D.symm, fun x hx => ?_⟩
  change D.symm (d (k x)) = F x
  rw [hde (hkR (closedBall_subset_closedBall (le_max_left R 1) hx))]
  exact congrArg D.symm (hD x).symm |>.trans (D.symm_apply_apply (F x))

end Extension

private abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Gluing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

private abbrev Param (U : Opens M) :=
  Diffeomorph (𝓡 n) (𝓡 n) (Model n) U ∞

private def openInverse (U : Opens M) (g : U → Model n) (y : M) : Model n := by
  classical
  exact if h : y ∈ U then g ⟨y, h⟩ else 0

private theorem openInverse_on (U : Opens M) (g : U → Model n) (y : U) :
    openInverse U g y = g y := by simp [openInverse, y.property]

private theorem openInverse_smooth (U : Opens M) {g : U → Model n}
    (hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g) (y : U) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (openInverse U g) (y : M) :=
  (contMDiffAt_subtype_iff (x := y)).mp
    (hg.congr (openInverse_on U g)).contMDiffAt

private theorem extend_param {U V : Opens M} (h : U ≤ V)
    (e : Param (n := n) U) (b : Param (n := n) V) (r : ℝ) :
    ∃ d : Param (n := n) V, ∀ x ∈ closedBall (0 : Model n) r, (d x : M) = e x := by
  let B : Model n → M := fun x => b x
  let W : Opens (Model n) :=
    ⟨B ⁻¹' (U : Set M), U.isOpen.preimage (continuous_subtype_val.comp b.continuous)⟩
  let f : Model n → W := fun x =>
    ⟨b.symm (Opens.inclusion h (e x)), by
      change (b (b.symm (Opens.inclusion h (e x))) : M) ∈ U
      rw [b.apply_symm_apply]
      exact (e x).property⟩
  let g : W → U := fun x => ⟨B x, x.property⟩
  have hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff W f).mp
    exact b.symm.contMDiff.comp ((contMDiff_inclusion h).comp e.contMDiff)
  have hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff U g).mp
    change ContMDiff (𝓡 n) (𝓡 n) ∞
      ((Subtype.val : V → M) ∘ (b ∘ (Subtype.val : W → Model n)))
    exact contMDiff_subtype_val.comp (b.contMDiff.comp contMDiff_subtype_val)
  let d : Diffeomorph (𝓡 n) (𝓡 n) (Model n) W ∞ :=
    { toFun := f
      invFun := e.symm ∘ g
      left_inv := by
        intro x
        change e.symm (g (f x)) = x
        have heq : g (f x) = e x := by
          apply Subtype.ext
          change (b (b.symm (Opens.inclusion h (e x))) : M) = _
          rw [b.apply_symm_apply]
        rw [heq, e.symm_apply_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        change b.symm (Opens.inclusion h (e (e.symm (g x)))) = (x : Model n)
        rw [e.apply_symm_apply]
        exact b.symm_apply_apply (x : Model n)
      contMDiff_toFun := hf
      contMDiff_invFun := e.symm.contMDiff.comp hg }
  obtain ⟨a, ha⟩ := extend_ball W d r
  refine ⟨a.trans b, fun x hx => ?_⟩
  change (b (a x) : M) = e x
  rw [ha x hx]
  change (b (b.symm (Opens.inclusion h (e x))) : M) = _
  rw [b.apply_symm_apply]

end Gluing

theorem OMA.solution : type_of% @OMA.S_mo_352189.main := by
  intro n M _ _ _ _ _ U hU hcover hcharts
  let b (i : ℕ) : Param (n := n) (U i) := (hcharts i).some.symm
  -- Include the radius i ball from each original chart available at stage i.
  let K (i : ℕ) : Set (U i) :=
    ⋃ j : Fin (i + 1), (Opens.inclusion (hU (Nat.le_of_lt_succ j.isLt)) ∘ b j) ''
      closedBall (0 : Model n) (i : ℝ)
  have hK (i : ℕ) : IsCompact (K i) := by
    apply isCompact_iUnion
    intro j
    apply (isCompact_closedBall _ _).image
    exact (contMDiff_inclusion (I := 𝓡 n) (n := ∞) (hU (Nat.le_of_lt_succ j.isLt))).continuous.comp
      (b j).continuous
  have hB (i : ℕ) (e : Param (n := n) (U i)) :
      ∃ r : ℝ, ∀ y ∈ K i, ‖e.symm y‖ < r := by
    obtain ⟨B, hB⟩ := (hK i).bddAbove_image e.symm.continuous.norm.continuousOn
    exact ⟨B + 1, fun y hy => (hB (mem_image_of_mem _ hy)).trans_lt (by linarith)⟩
  let B (i : ℕ) (e : Param (n := n) (U i)) := (hB i e).choose
  let State (i : ℕ) := Param (n := n) (U i) × ℝ
  let next (i : ℕ) (s : State i) : State (i + 1) :=
    let e := (extend_param (hU (Nat.le_succ i)) s.1 (b (i + 1)) s.2).choose
    (e, max (s.2 + 1) (B (i + 1) e))
  let s : (i : ℕ) → State i := Nat.rec (b 0, max 1 (B 0 (b 0))) next
  let e (i : ℕ) := (s i).1
  let r (i : ℕ) := (s i).2
  let F (i : ℕ) (x : Model n) : M := e i x
  have compat (i : ℕ) (x : Model n) (hx : x ∈ closedBall 0 (r i)) :
      F (i + 1) x = F i x :=
    (extend_param (hU (Nat.le_succ i)) (e i) (b (i + 1)) (r i)).choose_spec x hx
  have rgrow (i : ℕ) : r i + 1 ≤ r (i + 1) := by
    exact le_max_left _ _
  have rmono : Monotone r := monotone_nat_of_le_succ fun i => by linarith [rgrow i]
  have rlarge (i : ℕ) : (i : ℝ) + 1 ≤ r i := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      exact le_max_left _ _
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith [rgrow i]
  have rbound (i : ℕ) : B i (e i) ≤ r i := by
    cases i with
    | zero => exact le_max_right _ _
    | succ i => exact le_max_right _ _
  have stable (i j : ℕ) (hij : i ≤ j) (x : Model n) (hx : x ∈ ball 0 (r i)) :
      F j x = F i x := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      rw [compat j x (closedBall_subset_closedBall (rmono hij) (ball_subset_closedBall hx)), ih]
  have hball (x : Model n) : ∃ i, x ∈ ball (0 : Model n) (r i) := by
    obtain ⟨i, hi⟩ := exists_nat_gt ‖x‖
    refine ⟨i, mem_ball_zero_iff.mpr ?_⟩
    linarith [rlarge i]
  -- On each open ball the glued map agrees with an adjusted chart.
  let f (x : Model n) : M := F (hball x).choose x
  have agree (i : ℕ) (x : Model n) (hx : x ∈ ball 0 (r i)) : f x = F i x := by
    let j := (hball x).choose
    have hj : x ∈ ball 0 (r j) := (hball x).choose_spec
    change F j x = F i x
    rcases le_total i j with h | h
    · exact stable i j h x hx
    · exact (stable j i h x hj).symm
  have hF (i : ℕ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (F i) :=
    contMDiff_subtype_val.comp (e i).contMDiff
  have hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
    intro x
    obtain ⟨i, hi⟩ := hball x
    apply ((hF i) x).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hi] with z hz
    exact agree i z hz
  have hinj : Injective f := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hball x
    obtain ⟨j, hj⟩ := hball y
    have hx := ball_subset_ball (rmono (le_max_left i j)) hi
    have hy := ball_subset_ball (rmono (le_max_right i j)) hj
    rw [agree _ _ hx, agree _ _ hy] at hxy
    exact (e (max i j)).injective (Subtype.ext hxy)
  have hsurj : Surjective f := by
    intro y
    obtain ⟨j, hj⟩ : ∃ j, y ∈ U j := by
      have hy : y ∈ ⋃ i, (U i : Set M) := by rw [hcover]; trivial
      exact mem_iUnion.mp hy
    let z := (b j).symm ⟨y, hj⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
    let i := max j k
    have hji : j ≤ i := le_max_left _ _
    let y' : U i := ⟨y, hU hji hj⟩
    have hy' : y' ∈ K i := by
      apply mem_iUnion.mpr
      refine ⟨⟨j, Nat.lt_succ_of_le hji⟩, z, ?_, ?_⟩
      · apply mem_closedBall_zero_iff.mpr
        exact hk.le.trans (Nat.cast_le.mpr (le_max_right j k))
      · apply Subtype.ext
        change ((b j) ((b j).symm ⟨y, hj⟩) : M) = y
        rw [(b j).apply_symm_apply]
    let x := (e i).symm y'
    have hx : x ∈ ball 0 (r i) :=
      mem_ball_zero_iff.mpr (((hB i (e i)).choose_spec y' hy').trans_le (rbound i))
    refine ⟨x, ?_⟩
    rw [agree i x hx]
    change ((e i) ((e i).symm y') : M) = y
    rw [(e i).apply_symm_apply]
  let ef : Model n ≃ M := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hfinv : ContMDiff (𝓡 n) (𝓡 n) ∞ ef.symm := by
    intro y
    let x := ef.symm y
    have hxy : f x = y := ef.apply_symm_apply y
    obtain ⟨i, hi⟩ := hball x
    have hei : F i x = y := (agree i x hi).symm.trans hxy
    let V := F i '' ball 0 (r i)
    have hV : IsOpen V :=
      (U i).isOpen.isOpenMap_subtype_val.comp (e i).toHomeomorph.isOpenMap _ isOpen_ball
    have hyV : y ∈ V := ⟨x, hi, hei⟩
    have heq : ef.symm =ᶠ[𝓝 y] openInverse (U i) (e i).symm := by
      filter_upwards [hV.mem_nhds hyV] with z hz
      obtain ⟨w, hw, rfl⟩ := hz
      change ef.symm (F i w) = openInverse (U i) (e i).symm (e i w)
      rw [openInverse_on, (e i).symm_apply_apply, ← agree i w hw]
      exact ef.symm_apply_apply w
    have hloc := openInverse_smooth (U i) (e i).symm.contMDiff (e i x)
    change ContMDiffAt (𝓡 n) (𝓡 n) ∞ (openInverse (U i) (e i).symm) (F i x) at hloc
    rw [hei] at hloc
    exact hloc.congr_of_eventuallyEq heq
  exact ⟨({ toEquiv := ef, contMDiff_toFun := hf, contMDiff_invFun := hfinv } :
    Diffeomorph (𝓡 n) (𝓡 n) (Model n) M ∞).symm⟩
