import OMAReductions.R_mo_352189_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-352189.lean (author @deetilya)
-- Its Extension section (perturbation, compression, extension near zero) is reused unchanged;
-- the lemmas marked as added below adapt its conjugation argument to a partial coordinate change.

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


/-! ### Added for the step mo-352189.R1.H2: extending a partial coordinate change -/

private def conjPart (e : OpenPartialHomeomorph E E) (k : E → E) (y : E) : E := by
  classical
  exact if y ∈ e.target then e (k (e.symm y)) else y

private theorem conjPart_target (e : OpenPartialHomeomorph E E) (k : E → E) {y : E}
    (hy : y ∈ e.target) : conjPart e k y = e (k (e.symm y)) := by
  simp [conjPart, hy]

private theorem conjPart_not (e : OpenPartialHomeomorph E E) (k : E → E) {y : E}
    (hy : y ∉ e.target) : conjPart e k y = y := by
  simp [conjPart, hy]

private theorem conjPart_props (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    (k : SmoothEquiv E) {ρ : ℝ} (hρ : closedBall (0 : E) ρ ⊆ e.source)
    (hk : ∀ x, x ∉ closedBall (0 : E) ρ → k x = x) :
    (∀ x ∈ e.source, k x ∈ e.source) ∧ ContDiff ℝ ∞ (conjPart e k) := by
  have hkin : ∀ x ∈ closedBall (0 : E) ρ, k x ∈ closedBall (0 : E) ρ := by
    intro x hx
    by_contra h
    have h2 := hk (k x) h
    have h3 : k x = x := k.injective h2
    exact h (by rw [h3]; exact hx)
  have hsrc : ∀ x ∈ e.source, k x ∈ e.source := by
    intro x hx
    by_cases hb : x ∈ closedBall (0 : E) ρ
    · exact hρ (hkin x hb)
    · rw [hk x hb]
      exact hx
  refine ⟨hsrc, ?_⟩
  have hKc : IsClosed (e '' closedBall (0 : E) ρ) :=
    ((isCompact_closedBall (0 : E) ρ).image_of_continuousOn (he.continuousOn.mono hρ)).isClosed
  have hfix : ∀ y, y ∉ e '' closedBall (0 : E) ρ → conjPart e k y = y := by
    intro y hy
    by_cases ht : y ∈ e.target
    · rw [conjPart_target e k ht]
      have hn : e.symm y ∉ closedBall (0 : E) ρ := fun h => hy ⟨e.symm y, h, e.right_inv ht⟩
      rw [hk _ hn, e.right_inv ht]
    · exact conjPart_not e k ht
  have hksmooth : ContDiff ℝ ∞ (k : E → E) := contMDiff_iff_contDiff.mp k.contMDiff
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases ht : y ∈ e.target
  · have hsy : e.symm y ∈ e.source := e.map_target ht
    have h1 : ContDiffAt ℝ ∞ e.symm y := he'.contDiffAt (e.open_target.mem_nhds ht)
    have h2 : ContDiffAt ℝ ∞ (k : E → E) (e.symm y) := hksmooth.contDiffAt
    have h3 : ContDiffAt ℝ ∞ e (k (e.symm y)) :=
      he.contDiffAt (e.open_source.mem_nhds (hsrc _ hsy))
    have hc : ContDiffAt ℝ ∞ (fun z => e (k (e.symm z))) y := h3.comp y (h2.comp y h1)
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact conjPart_target e k hz
  · have hy : y ∉ e '' closedBall (0 : E) ρ := by
      rintro ⟨x, hx, rfl⟩
      exact ht (e.map_source (hρ hx))
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz
    exact hfix z hz

-- Conjugating a compactly supported smooth equivalence by a partial one.
private theorem conjugate_partial (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    (k : SmoothEquiv E) {ρ : ℝ} (hρ : closedBall (0 : E) ρ ⊆ e.source)
    (hk : ∀ x, x ∉ closedBall (0 : E) ρ → k x = x) :
    ∃ D : SmoothEquiv E, ∀ x ∈ e.source, D (e x) = e (k x) := by
  have hk' : ∀ x, x ∉ closedBall (0 : E) ρ → k.symm x = x := by
    intro x hx
    have h := hk x hx
    calc k.symm x = k.symm (k x) := by rw [h]
      _ = x := k.symm_apply_apply x
  obtain ⟨hs, hg⟩ := conjPart_props e he he' k hρ hk
  obtain ⟨hs', hg'⟩ := conjPart_props e he he' k.symm hρ hk'
  have left (y : E) : conjPart e k.symm (conjPart e k y) = y := by
    by_cases ht : y ∈ e.target
    · have hsy := e.map_target ht
      rw [conjPart_target e k ht, conjPart_target e k.symm (e.map_source (hs _ hsy)),
        e.left_inv (hs _ hsy), k.symm_apply_apply, e.right_inv ht]
    · rw [conjPart_not e k ht, conjPart_not e k.symm ht]
  have right (y : E) : conjPart e k (conjPart e k.symm y) = y := by
    by_cases ht : y ∈ e.target
    · have hsy := e.map_target ht
      rw [conjPart_target e k.symm ht, conjPart_target e k (e.map_source (hs' _ hsy)),
        e.left_inv (hs' _ hsy), k.apply_symm_apply, e.right_inv ht]
    · rw [conjPart_not e k.symm ht, conjPart_not e k ht]
  let D : SmoothEquiv E :=
    { toFun := conjPart e k
      invFun := conjPart e k.symm
      left_inv := left
      right_inv := right
      contMDiff_toFun := contMDiff_iff_contDiff.mpr hg
      contMDiff_invFun := contMDiff_iff_contDiff.mpr hg' }
  refine ⟨D, fun x hx => ?_⟩
  change conjPart e k (e x) = e (k x)
  rw [conjPart_target e k (e.map_source hx), e.left_inv hx]

-- The compression, rescaled so that it is supported within distance δ of the ball.
private theorem small_compression {r δ ε : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k : SmoothEquiv E, (∀ x, x ∉ closedBall (0 : E) (r + δ) → k x = x) ∧
      MapsTo k (closedBall 0 r) (closedBall 0 ε) := by
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  obtain ⟨k, hkout, hkin⟩ := compression (E := E) (mul_pos hδi hr) (mul_pos hδi hε)
  refine ⟨((scale δ hδ.ne').symm.trans k).trans (scale δ hδ.ne'), fun x hx => ?_,
    fun x hx => ?_⟩
  · change δ • k (δ⁻¹ • x) = x
    have hn : δ⁻¹ • x ∉ closedBall (0 : E) (δ⁻¹ * r + 1) := by
      intro h
      apply hx
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδi.le] at h
      rw [mem_closedBall_zero_iff]
      have h2 := mul_le_mul_of_nonneg_left h hδ.le
      have e1 : δ * (δ⁻¹ * ‖x‖) = ‖x‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      have e2 : δ * (δ⁻¹ * r + 1) = r + δ := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, mul_one]
      rw [e1, e2] at h2
      exact h2
    rw [hkout _ hn, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  · change δ • k (δ⁻¹ • x) ∈ closedBall (0 : E) ε
    have hx' : δ⁻¹ • x ∈ closedBall (0 : E) (δ⁻¹ * r) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδi.le]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hδi.le
    have h1 := mem_closedBall_zero_iff.mp (hkin hx')
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    calc δ * ‖k (δ⁻¹ • x)‖ ≤ δ * (δ⁻¹ * ε) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = ε := by rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]

-- A smooth coordinate change near a closed ball agrees there with a global one.
private theorem partial_extend_ball (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    {r : ℝ} (hr : 0 < r) (hsub : closedBall (0 : E) r ⊆ e.source) :
    ∃ Φ : SmoothEquiv E, EqOn Φ e (closedBall 0 r) := by
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall (0 : E) r).exists_cthickening_subset_open
    e.open_source hsub
  rw [cthickening_closedBall hδ.le hr.le] at hδsub
  let χ : ContDiffBump (0 : E) := ⟨r, r + δ / 2, hr, by linarith⟩
  let F : E → E := fun x => χ x • e x
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ e.source
    · exact χ.contDiff.contDiffAt.smul (he.contDiffAt (e.open_source.mem_nhds hx))
    · have hx' : x ∉ tsupport (χ : E → ℝ) := by
        rw [χ.tsupport_eq]
        intro h
        exact hx (hδsub (closedBall_subset_closedBall
          (show r + δ / 2 ≤ δ + r by linarith) h))
      have hz : F =ᶠ[𝓝 x] fun _ => (0 : E) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx'] with y hy
        have hy' : y ∉ tsupport (χ : E → ℝ) := hy
        simp [F, image_eq_zero_of_notMem_tsupport hy']
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hFe : ∀ x ∈ closedBall (0 : E) r, F x = e x := by
    intro x hx
    have h1 : χ x = 1 := χ.one_of_mem_closedBall hx
    simp only [F, h1, one_smul]
  have h0 : (0 : E) ∈ e.source := hsub (mem_closedBall_self hr.le)
  have hFd : DifferentiableAt ℝ F 0 := hF.differentiable (by simp) 0
  have hgd : DifferentiableAt ℝ e.symm (F 0) := by
    rw [hFe 0 (mem_closedBall_self hr.le)]
    exact (he'.contDiffAt (e.open_target.mem_nhds (e.map_source h0))).differentiableAt
      (by simp)
  have hcomp : (e.symm ∘ F) =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [ball_mem_nhds (0 : E) hr] with x hx
    change e.symm (F x) = x
    rw [hFe x (ball_subset_closedBall hx)]
    exact e.left_inv (hsub (ball_subset_closedBall hx))
  have hlinear : LeftInverse (fderiv ℝ e.symm (F 0)) (fderiv ℝ F 0) := by
    have H := hgd.hasFDerivAt.comp (0 : E) hFd.hasFDerivAt
    have H2 : HasFDerivAt (e.symm ∘ F) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hcomp
    have H3 := H.unique H2
    intro x
    exact congrArg (fun A : E →L[ℝ] E => A x) H3
  let L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F 0).toLinearMap
    hlinear.injective).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : E →L[ℝ] E) 0 := by
    convert hFd.hasFDerivAt using 1
    ext x
    rfl
  obtain ⟨t, ht, d, hde⟩ := extend_near_zero hF hL
  have hεpos : 0 < min t r := lt_min ht hr
  obtain ⟨k, hkout, hkin⟩ := small_compression (E := E) hr (half_pos hδ) hεpos
  have hρ : closedBall (0 : E) (r + δ / 2) ⊆ e.source := fun y hy =>
    hδsub (closedBall_subset_closedBall (show r + δ / 2 ≤ δ + r by linarith) hy)
  obtain ⟨D, hD⟩ := conjugate_partial e he he' k hρ hkout
  refine ⟨(k.trans d).trans D.symm, fun x hx => ?_⟩
  have hx' : k x ∈ closedBall (0 : E) (min t r) := hkin hx
  change D.symm (d (k x)) = e x
  rw [hde (closedBall_subset_closedBall (min_le_left t r) hx'),
    hFe _ (closedBall_subset_closedBall (min_le_right t r) hx'), ← hD x (hsub hx),
    D.symm_apply_apply]

end Extension

theorem OMA.solution : OMA.R_mo_352189_R1.H2 := by
  intro n
  try dsimp only
  intro e r hr hsub
  obtain ⟨Φ, hΦ⟩ := partial_extend_ball (E := EuclideanSpace ℝ (Fin n)) e.toOpenPartialHomeomorph
    (contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_toFun)
    (contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_invFun) hr hsub
  exact ⟨Φ, fun x hx => hΦ (ball_subset_closedBall hx)⟩
