import OMAStatements.S_mo_495413
import Mathlib

open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Laplacian

noncomputable section

namespace OMA.Mo495413

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def H (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

private theorem lap_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (x : E) : Δ f x = ∑ i, H f x (b i) (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  rfl

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 600000 in
private theorem hessian_line {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv (fun t : ℝ => f (x + t • v))) (H f x v v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (x + (0 : ℝ) • v) := by
    simpa using (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v) (H f x v v) 0 := by
    simpa [H, Function.comp_def] using
      (hdf.hasFDerivAt.comp_hasDerivAt 0 hd).clm_apply (hasDerivAt_const (0 : ℝ) v)
  refine h.congr_of_eventuallyEq ?_
  have he : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (x + t • v) :=
    hd.continuousAt.eventually (by simpa using hf.eventually (by simp))
  filter_upwards [he] with t ht
  exact (ht.differentiableAt two_ne_zero).deriv_comp_add_smul

private theorem second_nonpos {g : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMax g 0) (hg : ContinuousAt g 0) (hd : HasDerivAt (deriv g) a 0) :
    a ≤ 0 := by
  by_contra! ha
  have h₀ := hm.deriv_eq_zero
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < deriv g t := by
    have := (tendsto_order.1 hd.tendsto_slope_zero_right).1 0 ha
    filter_upwards [this, self_mem_nhdsWithin] with t ht ht'
    have hp : 0 < t := ht'
    simpa [h₀, smul_eq_mul, inv_pos.mpr hp] using ht
  have hmn : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≤ g 0 := nhdsWithin_le_nhds hm
  obtain ⟨d, hd₀, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (he.and hmn)
  have hd₀' : 0 < d := hd₀
  let c := d / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c < d := by dsimp [c]; linarith
  have hcont : ContinuousOn g (Icc 0 c) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      exact hg.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero
        (ne_of_gt (hpos ⟨h, ht.2.trans_lt hcd⟩).1)).continuousAt.continuousWithinAt
  have hinc := strictMonoOn_of_deriv_pos (convex_Icc 0 c) hcont (by
    intro t ht
    rw [interior_Icc] at ht
    exact (hpos ⟨ht.1, ht.2.trans hcd⟩).1)
  exact (not_lt_of_ge (hpos ⟨hc, hcd⟩).2)
    (hinc ⟨le_rfl, hc.le⟩ ⟨hc.le, le_rfl⟩ hc)

private theorem lap_nonpos_at_max {f : E → ℝ} {x : E}
    (hm : IsLocalMax f x) (hf : ContDiffAt ℝ 2 f x) : Δ f x ≤ 0 := by
  rw [lap_eq (stdOrthonormalBasis ℝ E)]
  apply Finset.sum_nonpos
  intro i _
  let v := stdOrthonormalBasis ℝ E i
  have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have hm' : IsLocalMax (fun t : ℝ => f (x + t • v)) 0 := by
    apply IsLocalMax.comp_continuous (g := fun t : ℝ => x + t • v) _ hc
    simpa using hm
  have hc' : ContinuousAt f (x + (0 : ℝ) • v) := by simpa using hf.continuousAt
  exact second_nonpos hm' (ContinuousAt.comp (g := f) hc' hc) (hessian_line hf)

private theorem lap_linear (l : E →L[ℝ] ℝ) (x : E) : Δ (⇑l) x = 0 := by
  rw [lap_eq (stdOrthonormalBasis ℝ E)]
  simp [H, show fderiv ℝ (⇑l) = fun _ => l from funext fun _ => l.fderiv]

private theorem lap_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  rw [lap_eq (stdOrthonormalBasis ℝ E)]
  let L : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have he : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = ⇑L := by
    funext y
    ext z
    simp [L, fderiv_norm_sq_apply]
    rfl
  have hL : fderiv ℝ (⇑L) x = L := L.fderiv
  simp only [H, he, hL]
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ E), (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      let z := stdOrthonormalBasis ℝ E i
      change 2 * ⟪z, z⟫ = 2
      rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow, mul_one]
    _ = _ := by simp [mul_comm]

private theorem lap_linear_sq (v x : E) :
    Δ (fun y : E => ⟪v, y⟫ ^ 2) x = 2 * ‖v‖ ^ 2 := by
  let l : E →L[ℝ] ℝ := innerSL ℝ v
  have he : fderiv ℝ (fun y : E => ⟪v, y⟫ ^ 2) = ⇑((2 : ℝ) • l.smulRight l) := by
    funext y
    have hd := (l.hasFDerivAt (x := y)).pow 2
    simpa [l, pow_one, smul_smul, mul_comm] using hd.fderiv
  rw [lap_eq (stdOrthonormalBasis ℝ E)]
  simp only [H, he, ContinuousLinearMap.fderiv, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, l, innerSL_apply_apply]
  rw [← Finset.mul_sum]
  simp_rw [← pow_two, OrthonormalBasis.sum_sq_inner_left]

set_option maxHeartbeats 600000 in
private theorem weak_max [Nontrivial E] {f : E → ℝ} {K : Set E} {x : E}
    (hK : IsCompact K) (hx : x ∈ K) (hc : ContinuousOn f K)
    (hd : ∀ y ∈ interior K, ContDiffAt ℝ 2 f y)
    (hl : ∀ y ∈ interior K, 0 ≤ Δ f y)
    (hb : ∀ y ∈ K \ interior K, f y ≤ 0) : f x ≤ 0 := by
  by_contra! hp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let ε := f x / (2 * (R ^ 2 + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let q : E → ℝ := fun y => ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  let g : E → ℝ := f + ε • q
  obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (hc.add (hq.continuous.continuousOn.const_smul ε))
  have hgx : f x ≤ g x := by
    change f x ≤ f x + ε * ‖x‖ ^ 2
    exact le_add_of_nonneg_right (by positivity)
  have hyi : y ∈ interior K := by
    by_contra hn
    have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hR hy)
    have hbound : ‖y‖ ^ 2 ≤ R ^ 2 := by gcongr
    have hsmall : ε * R ^ 2 < f x := by
      have hh : ε * (2 * (R ^ 2 + 1)) = f x := by
        dsimp [ε]
        exact div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_pos hε (show 0 < R ^ 2 + 2 by positivity)]
    have hyb := hb y ⟨hy, hn⟩
    have hgy : g y ≤ ε * R ^ 2 := by
      change f y + ε * ‖y‖ ^ 2 ≤ ε * R ^ 2
      linarith [mul_le_mul_of_nonneg_left hbound hε.le]
    exact (not_lt_of_ge ((hgx.trans (hm hx)).trans hgy)) hsmall
  have hcd : ContDiffAt ℝ 2 g y := (hd y hyi).add (hq.contDiffAt.const_smul ε)
  have hnon := lap_nonpos_at_max (hm.isLocalMax (mem_interior_iff_mem_nhds.1 hyi)) hcd
  have he : Δ g y = Δ f y + ε * (2 * (Module.finrank ℝ E : ℝ)) := by
    change Δ (f + (fun z => ε • q z)) y = _
    rw [(hd y hyi).laplacian_add (hq.contDiffAt.const_smul ε)]
    change Δ f y + Δ (ε • q) y = _
    rw [laplacian_smul ε hq.contDiffAt, lap_norm_sq]
    rfl
  rw [he] at hnon
  have hdim : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [hl y hyi, mul_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hdim)]

private theorem harmonic_translate {f : E → ℝ} {s : Set E}
    (hf : HarmonicOnNhd f s) (a : E) :
    HarmonicOnNhd (fun x => f (a + x)) ((a + ·) ⁻¹' s) := by
  intro x hx
  have h := hf (a + x) hx
  have hl : Δ (fun y => f (a + y)) = fun y => Δ f (a + y) := by
    funext y
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E),
      laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdOrthonormalBasis ℝ E)]
    simp only [iteratedFDeriv_comp_add_left]
  refine ⟨h.1.comp x (by fun_prop), ?_⟩
  rw [hl]
  exact ((show ContinuousAt (a + ·) x by fun_prop).tendsto.eventually h.2)

private theorem harmonic_isometry {f : E → ℝ} {s : Set E}
    (hf : HarmonicOnNhd f s) (A : E ≃ₗᵢ[ℝ] E) :
    HarmonicOnNhd (f ∘ A) (A ⁻¹' s) := by
  intro x hx
  have h := hf (A x) hx
  let b := stdOrthonormalBasis ℝ E
  have hl : Δ (f ∘ A) = (Δ f) ∘ A := by
    funext y
    have he := A.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
      (x := y) (mem_univ _) 2
    simp only [preimage_univ, iteratedFDerivWithin_univ] at he
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    change (∑ i, iteratedFDeriv ℝ 2 (f ∘ A) y ![b i, b i]) = Δ f (A y)
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map A)]
    apply Finset.sum_congr rfl
    intro i _
    change (iteratedFDeriv ℝ 2 (f ∘ A.toContinuousLinearEquiv) y) _ = _
    rw [he]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      OrthonormalBasis.map_apply]
    congr 1
    ext j
    fin_cases j <;> rfl
  refine ⟨h.1.comp x (by fun_prop), ?_⟩
  rw [hl]
  exact A.continuous.continuousAt.tendsto.eventually h.2

/-- Reflection through the hyperplane perpendicular to the given vector. -/
private def mirror (v : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ v)ᗮ.reflection

omit [FiniteDimensional ℝ E] in
private theorem mirror_apply (v z : E) :
    mirror v z = z - (2 * (⟪v, z⟫ / ‖v‖ ^ 2)) • v := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub]
  rw [two_smul, two_mul, add_smul, RCLike.ofReal_real_eq_id, id_eq]

set_option maxHeartbeats 600000 in
private theorem half_ball_comparison [Nontrivial E] {u : E → ℝ} {M R : ℝ} {v : E}
    (hu : HarmonicOnNhd u (ball 0 R)) (hc : ContinuousOn u (closedBall 0 R))
    (hM : 0 ≤ M) (hR : 0 < R) (hv : ‖v‖ = 1)
    (hb : ∀ z ∈ closedBall (0 : E) R, |u z| ≤ M) {t : ℝ}
    (ht : 0 ≤ t) (htR : t ≤ R) :
    u (t • v) - u (-(t • v)) ≤ (2 * M / R ^ 2) * ((Module.finrank ℝ E : ℝ) + 1) * R * t := by
  let d : ℝ := Module.finrank ℝ E
  let l : E →L[ℝ] ℝ := innerSL ℝ v
  let K := closedBall (0 : E) R ∩ {z | 0 ≤ l z}
  -- The quadratic barrier dominates the spherical part and is nonnegative on the flat part.
  let q₁ : E → ℝ := fun z => ‖z‖ ^ 2
  let q₂ : E → ℝ := fun z => (l z) ^ 2
  let q : E → ℝ := (q₁ - (d + 1) • q₂) + ((d + 1) * R) • (⇑l)
  let A := mirror v
  let p := u - u ∘ A
  let c := 2 * M / R ^ 2
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hnorm (z : E) : |l z| ≤ ‖z‖ := by
    simpa [l, Real.norm_eq_abs, hv] using norm_inner_le_norm (𝕜 := ℝ) v z
  have hA (z : E) : A z = z - (2 * l z) • v := by simp [A, mirror_apply, hv, l]
  have hmA : MapsTo A (ball (0 : E) R) (ball 0 R) := by
    intro z hz
    rw [mem_ball_zero_iff, A.norm_map]
    exact mem_ball_zero_iff.1 hz
  have hmAC : MapsTo A (closedBall (0 : E) R) (closedBall 0 R) := by
    intro z hz
    rw [mem_closedBall_zero_iff, A.norm_map]
    exact mem_closedBall_zero_iff.1 hz
  have hpA : HarmonicOnNhd (u ∘ A) (ball 0 R) := (harmonic_isometry hu A).mono hmA
  have hpr : HarmonicOnNhd p (ball 0 R) := hu.sub hpA
  have hpc : ContinuousOn p (closedBall 0 R) := hc.sub (hc.comp A.continuous.continuousOn hmAC)
  have hq₁ : ContDiff ℝ 2 q₁ := contDiff_norm_sq ℝ
  have hq₂ : ContDiff ℝ 2 q₂ := l.contDiff.pow 2
  have hq₂s : ContDiff ℝ 2 ((d + 1) • q₂) := by
    change ContDiff ℝ 2 (fun z => (d + 1) • q₂ z)
    exact hq₂.const_smul (d + 1)
  have hqsub : ContDiff ℝ 2 (q₁ - (d + 1) • q₂) := hq₁.sub hq₂s
  have hqlin : ContDiff ℝ 2 (((d + 1) * R) • (⇑l)) := by
    change ContDiff ℝ 2 (fun z => ((d + 1) * R) • l z)
    exact l.contDiff.const_smul ((d + 1) * R)
  have hq : ContDiff ℝ 2 q := hqsub.add hqlin
  have hql (z : E) : Δ q z = -2 := by
    have e₁ := (hqsub.contDiffAt (x := z)).laplacian_add hqlin.contDiffAt
    have e₂ := (hq₁.contDiffAt (x := z)).laplacian_sub hq₂s.contDiffAt
    change Δ q z = -2
    rw [show Δ q z = _ from e₁, e₂,
      laplacian_smul _ hq₂.contDiffAt, laplacian_smul _ l.contDiff.contDiffAt, lap_linear]
    change Δ (fun y : E => ‖y‖ ^ 2) z -
      (d + 1) * Δ (fun y : E => ⟪v, y⟫ ^ 2) z + _ = _
    rw [lap_norm_sq, lap_linear_sq, hv]
    change 2 * d - (d + 1) * (2 * 1 ^ 2) + ((d + 1) * R) * 0 = _
    ring
  have q_apply (z : E) :
      q z = ‖z‖ ^ 2 - (d + 1) * (l z) ^ 2 + ((d + 1) * R) * l z := rfl
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const l.continuous)
  have hKi : interior K ⊆ ball (0 : E) R := by
    rw [← interior_closedBall _ hR.ne']
    exact interior_mono inter_subset_left
  have hKr (z : E) (hz : z ∈ K) (hzi : z ∉ interior K) :
      ‖z‖ = R ∨ l z = 0 := by
    by_contra! h
    apply hzi
    have hzR : ‖z‖ < R := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) h.1
    have hzL : 0 < l z := lt_of_le_of_ne hz.2 (Ne.symm h.2)
    apply mem_interior_iff_mem_nhds.2
    exact inter_mem (show closedBall (0 : E) R ∈ 𝓝 z from
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR)) ball_subset_closedBall)
      (mem_of_superset ((isOpen_lt continuous_const l.continuous).mem_nhds hzL)
        fun y hy => (show 0 ≤ l y from le_of_lt hy))
  have htv : l (t • v) = t := by simp [l, hv]
  have htN : ‖t • v‖ = t := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hv]
  have htvK : t • v ∈ K := ⟨mem_closedBall_zero_iff.2 (htN.trans_le htR), by
    change 0 ≤ l (t • v)
    rwa [htv]⟩
  have hw : (p - c • q) (t • v) ≤ 0 := by
    apply weak_max hK htvK ((hpc.sub (hq.continuous.continuousOn.const_smul c)).mono inter_subset_left)
    · intro z hz
      exact (hpr z (hKi hz)).1.sub (hq.contDiffAt.const_smul c)
    · intro z hz
      have hpz := hpr z (hKi hz)
      change 0 ≤ Δ (p - (fun z => c • q z)) z
      rw [hpz.1.laplacian_sub (hq.contDiffAt.const_smul c)]
      change 0 ≤ Δ p z - Δ (c • q) z
      rw [hpz.2.eq_of_nhds, laplacian_smul _ hq.contDiffAt, hql]
      change 0 ≤ 0 - c * (-2)
      linarith
    · intro z hz
      rcases hKr z hz.1 hz.2 with h | h
      · have hzA : A z ∈ closedBall (0 : E) R := hmAC hz.1.1
        have hzl : l z ≤ R := (le_abs_self _).trans ((hnorm z).trans h.le)
        have hqz : R ^ 2 ≤ q z := by
          have hzl₀ : 0 ≤ l z := hz.1.2
          have hmul := mul_nonneg (mul_nonneg (by positivity : 0 ≤ d + 1) hzl₀)
            (sub_nonneg.mpr hzl)
          rw [q_apply, h]
          nlinarith
        have hpz : p z ≤ 2 * M := by
          have h₁ := (abs_le.1 (hb z hz.1.1)).2
          have h₂ := (abs_le.1 (hb (A z) hzA)).1
          change u z - u (A z) ≤ _
          linarith
        have hcR : c * R ^ 2 = 2 * M := div_mul_cancel₀ _ (by positivity)
        change p z - c * q z ≤ 0
        linarith [mul_le_mul_of_nonneg_left hqz hc₀]
      · have hAz : A z = z := by simp [hA, h]
        change u z - u (A z) - c * q z ≤ 0
        rw [hAz, sub_self, zero_sub, neg_nonpos]
        apply mul_nonneg hc₀
        simp [q_apply, h]
  have hAv : A (t • v) = -(t • v) := by
    rw [hA, htv, ← sub_smul, ← neg_smul]
    congr 1
    ring
  have hqv : q (t • v) ≤ (d + 1) * R * t := by
    rw [q_apply, htN, htv]
    nlinarith [mul_nonneg hd (sq_nonneg t)]
  change u (t • v) - u (A (t • v)) - c * q (t • v) ≤ 0 at hw
  rw [hAv] at hw
  linarith [mul_le_mul_of_nonneg_left hqv hc₀]

private theorem centered_difference_bound [Nontrivial E] {u : E → ℝ} {M R : ℝ} {x v : E}
    (hu : HarmonicOnNhd u (ball x R)) (hc : ContinuousOn u (closedBall x R))
    (hM : 0 ≤ M) (hR : 0 < R) (hv : ‖v‖ = 1)
    (hb : ∀ z ∈ closedBall x R, |u z| ≤ M) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    |u (x + t • v) - u (x + -(t • v))| ≤
      (2 * M / R ^ 2) * ((Module.finrank ℝ E : ℝ) + 1) * R * t := by
  let g : E → ℝ := fun z => u (x + z)
  have hmap : MapsTo (x + ·) (closedBall (0 : E) R) (closedBall x R) := by
    intro z hz
    simpa [mem_closedBall, dist_eq_norm] using hz
  have hgc : ContinuousOn g (closedBall 0 R) := hc.comp (by fun_prop) hmap
  have hgh : HarmonicOnNhd g (ball 0 R) := (harmonic_translate hu x).mono (by
      intro z hz
      simpa [mem_ball, dist_eq_norm] using hz)
  have hgb : ∀ z ∈ closedBall (0 : E) R, |g z| ≤ M := fun z hz => hb _ (hmap hz)
  have ha := half_ball_comparison hgh hgc hM hR hv hgb ht htR
  have ha' := half_ball_comparison hgh.neg hgc.neg hM hR hv
    (fun z hz => by simpa only [Pi.neg_apply, abs_neg] using hgb z hz) ht htR
  apply abs_le.2
  constructor
  · change -_ ≤ g (t • v) - g (-(t • v))
    simp only [Pi.neg_apply] at ha'
    linarith
  · exact ha

set_option maxHeartbeats 600000 in
/-- Continuous uniform limits of harmonic functions have vanishing boundary-scaled gradients. -/
private theorem scaled_gradient [Nontrivial E] {ι : Type*} {p : Filter ι} [p.NeBot]
    {G : ι → E → ℝ} {f : E → ℝ}
    (hu : TendstoUniformlyOn G f p (closedBall 0 1))
    (hG : ∀ᶠ k in p, HarmonicOnNhd (G k) (ball 0 1) ∧ ContinuousOn (G k) (closedBall 0 1))
    (hf : DifferentiableOn ℝ f (ball 0 1)) {ξ : E} (hξ : ‖ξ‖ = 1) (w : E) :
    Tendsto (fun r : ℝ => (1 - r) * fderiv ℝ f (r • ξ) w) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousOn f (closedBall 0 1) :=
    hu.continuousOn (hG.frequently.mono fun _ hk => hk.2)
  suffices hunit : ∀ v : E, ‖v‖ = 1 →
      Tendsto (fun r : ℝ => (1 - r) * fderiv ℝ f (r • ξ) v) (𝓝[<] 1) (𝓝 0) by
    by_cases hw : w = 0
    · simp [hw]
    · have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
      let v := ‖w‖⁻¹ • w
      have hv : ‖v‖ = 1 := by simp [v, norm_smul, hnorm.ne']
      have hwv : ‖w‖ • v = w := by simp [v, smul_smul, hnorm.ne']
      have h := (hunit v hv).const_mul ‖w‖
      rw [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun r => ?_)
      conv_rhs => rw [← hwv]
      simp only [map_smul, smul_eq_mul]
      ring
  intro v hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d : ℝ := Module.finrank ℝ E
  let M := ε / (8 * (d + 1))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hεM : 2 * (d + 1) * (2 * M) = ε / 2 := by
    dsimp [M]
    field_simp
    ring
  have hξK : ξ ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hξ.le
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 (hc ξ hξK) M hM
  have hr₀ : max 0 (1 - δ / 2) < (1 : ℝ) := max_lt (by norm_num) (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hr₀] with r hr
  have hrpos : 0 < r := (le_max_left _ _).trans_lt hr.1
  have hrnear : 1 - δ / 2 < r := (le_max_right _ _).trans_lt hr.1
  let x := r • ξ
  let R := (1 - r) / 2
  have hR : 0 < R := by dsimp [R]; linarith [hr.2]
  have hxnorm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hξ]
  have hx : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (hxnorm.trans_lt hr.2)
  have hsub : closedBall x R ⊆ ball (0 : E) 1 := by
    intro z hz
    apply mem_ball.2
    have hh := dist_triangle z x (0 : E)
    rw [dist_zero_right, dist_zero_right, hxnorm] at hh
    have := mem_closedBall.1 hz
    rw [dist_zero_right]
    dsimp [R] at *
    linarith [hr.2]
  have hs : closedBall x R ⊆ closedBall (0 : E) 1 := hsub.trans ball_subset_closedBall
  have hdist : dist x ξ = 1 - r := by
    rw [dist_eq_norm, show x - ξ = (r - 1) • ξ by dsimp [x]; module, norm_smul,
      Real.norm_eq_abs, hξ, mul_one, abs_of_nonpos (sub_nonpos.2 hr.2.le)]
    ring
  have hsmall : ∀ z ∈ closedBall x R, |f z - f ξ| < M := by
    intro z hz
    apply hδf (hs hz)
    have htri := dist_triangle z x ξ
    rw [hdist] at htri
    have := mem_closedBall.1 hz
    dsimp [R] at *
    linarith
  have hclose := Metric.tendstoUniformlyOn_iff.1 hu M hM
  have halfdiff (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R) :
      |f (x + t • v) - f (x + -(t • v))| ≤
        (2 * (2 * M) / R ^ 2) * (d + 1) * R * t := by
    have htN : ‖t • v‖ = t := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hv]
    have hplus : x + t • v ∈ closedBall x R := by simpa [mem_closedBall, dist_eq_norm, htN]
    have hminus : x + -(t • v) ∈ closedBall x R := by simpa [mem_closedBall, dist_eq_norm, htN]
    refine le_of_tendsto_of_tendsto
      (((hu.tendsto_at (hs hplus)).sub (hu.tendsto_at (hs hminus))).abs) tendsto_const_nhds ?_
    filter_upwards [hG, hclose] with k hk hkn
    let u : E → ℝ := G k - fun _ => f ξ
    have hub : ∀ z ∈ closedBall x R, |u z| ≤ 2 * M := by
      intro z hz
      have ha := hkn z (hs hz)
      rw [dist_comm, Real.dist_eq] at ha
      change |G k z - f ξ| ≤ 2 * M
      rw [show G k z - f ξ = (G k z - f z) + (f z - f ξ) by ring]
      exact (abs_add_le ..).trans (by linarith [hsmall z hz])
    have hsub' : ball x R ⊆ ball (0 : E) 1 := ball_subset_closedBall.trans hsub
    have hh := centered_difference_bound ((hk.1.mono hsub').sub (harmonicOnNhd_const (s := ball x R) (f ξ)))
      ((hk.2.mono hs).sub continuousOn_const) (show 0 ≤ 2 * M by positivity)
      hR hv hub ht htR
    simpa only [u, Pi.sub_apply, sub_sub_sub_cancel_right] using hh
  have hfd : DifferentiableAt ℝ f x := (hf x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  let a := fderiv ℝ f x v
  let g : ℝ → ℝ := fun t => f (x + t • v) - f (x + -(t • v))
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hpath' : HasDerivAt (fun t : ℝ => x + -(t • v)) (-v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).neg).const_add x
  have hfa : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hfd.hasFDerivAt
  have hfa' : HasFDerivAt f (fderiv ℝ f x) (x + -((0 : ℝ) • v)) := by
    simpa using hfd.hasFDerivAt
  have hder : HasDerivAt g (2 * a) 0 := by
    have hh := (hfa.comp_hasDerivAt 0 hpath).sub (hfa'.comp_hasDerivAt 0 hpath')
    change HasDerivAt g (fderiv ℝ f x v - fderiv ℝ f x (-v)) 0 at hh
    exact hh.congr_deriv (by rw [map_neg]; dsimp [a]; ring)
  let B := (2 * (2 * M) / R ^ 2) * (d + 1) * R
  have hbound : |2 * a| ≤ B := by
    refine le_of_tendsto hder.tendsto_slope_zero_right.abs ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    simpa [g, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht.1)] using
      (show t⁻¹ * |g t| ≤ B from by
        have h := (mul_le_mul_of_nonneg_left (halfdiff t ht.1.le ht.2.le)
          (inv_nonneg.mpr ht.1.le))
        change _ ≤ t⁻¹ * (B * t) at h
        rwa [mul_left_comm, inv_mul_cancel₀ ht.1.ne', mul_one] at h)
  have hscaled : (2 * R) * |a| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound
    have h₁ := mul_le_mul_of_nonneg_left hbound hR.le
    have h₂ : R * B = 2 * (d + 1) * (2 * M) := by
      dsimp [B]
      field_simp
    rw [h₂, hεM] at h₁
    linarith
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (sub_pos.2 hr.2)]
  have he : 1 - r = 2 * R := by dsimp [R]; ring
  rw [he]
  exact hscaled.trans_lt (by linarith)

private theorem ball_comparison [Nontrivial E] {u : E → ℝ} {M : ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hc : ContinuousOn u (closedBall 0 1))
    (hb : ∀ z ∈ sphere (0 : E) 1, |u z| ≤ M) :
    ∀ z ∈ closedBall (0 : E) 1, |u z| ≤ M := by
  have aux (g : E → ℝ) (hg : HarmonicOnNhd g (ball 0 1))
      (hgc : ContinuousOn g (closedBall 0 1)) (hgb : ∀ z ∈ sphere (0 : E) 1, g z ≤ M)
      (z : E) (hz : z ∈ closedBall 0 1) : g z ≤ M := by
    let f : E → ℝ := g - fun _ => M
    have hf := hg.sub (harmonicOnNhd_const (s := ball (0 : E) 1) M)
    have hi : interior (closedBall (0 : E) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
    have hm : f z ≤ 0 := by
      apply weak_max (isCompact_closedBall _ _) hz (hgc.sub continuousOn_const)
      · rw [hi]
        exact fun y hy => (hf y hy).1
      · rw [hi]
        exact fun y hy => ((hf y hy).2.eq_of_nhds).ge
      · rw [hi, closedBall_sdiff_ball]
        exact fun y hy => sub_nonpos.2 (hgb y hy)
    exact sub_nonpos.1 hm
  intro z hz
  exact abs_le.2 ⟨neg_le.mp (aux (-u) hu.neg hc.neg
    (fun y hy => neg_le.mp (abs_le.1 (hb y hy)).1) z hz),
    aux u hu hc (fun y hy => (abs_le.1 (hb y hy)).2) z hz⟩

private def turn (ξ v : E) (t : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (mirror ξ).trans (mirror (ξ + t • v))

private def turnVelocity (ξ v : E) : E →L[ℝ] E :=
  (2 : ℝ) • (rankOne ℝ v ξ - rankOne ℝ ξ v)

omit [FiniteDimensional ℝ E] in
private theorem turn_zero (ξ v z : E) : turn ξ v 0 z = z := by
  simp [turn, mirror]

omit [FiniteDimensional ℝ E] in
private theorem turn_smooth {ξ v : E} (hξ : ‖ξ‖ = 1) (hv : ⟪ξ, v⟫ = 0) :
    ContDiff ℝ 1 (fun p : ℝ × E => turn ξ v p.1 p.2) := by
  have hn (t : ℝ) : ‖ξ + t • v‖ ^ 2 ≠ 0 := by
    have : ⟪ξ, ξ + t • v⟫ = 1 := by
      simp [inner_add_right, real_inner_smul_right, hξ, hv]
    intro he
    have hz : ξ + t • v = 0 := norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp he)
    simp [hz] at this
  have hn' : ContDiff ℝ 1 (fun p : ℝ × E => ‖ξ + p.1 • v‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (by fun_prop)
  have hl : ContDiff ℝ 1 (fun p : ℝ × E => ⟪ξ + p.1 • v, mirror ξ p.2⟫) :=
    ContDiff.inner ℝ (by fun_prop) ((mirror ξ).toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have hdiv := hl.div hn' fun p => hn p.1
  simp only [turn, LinearIsometryEquiv.trans_apply, mirror_apply (ξ + _ • v)]
  exact ((mirror ξ).toContinuousLinearEquiv.contDiff.comp contDiff_snd).sub
    ((hdiv.const_smul (2 : ℝ)).smul (by fun_prop))

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 600000 in
private theorem turn_deriv {ξ v : E} (hξ : ‖ξ‖ = 1) (hv : ⟪ξ, v⟫ = 0) (z : E) :
    HasDerivAt (fun t : ℝ => turn ξ v t z) (turnVelocity ξ v z) 0 := by
  let y := mirror ξ z
  have hξξ : ⟪ξ, ξ⟫ = 1 := by simp [hξ]
  have hpath : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hnum : HasDerivAt (fun t : ℝ => ⟪ξ + t • v, y⟫) ⟪v, y⟫ 0 := by
    simpa using HasDerivAt.inner ℝ hpath (hasDerivAt_const (0 : ℝ) y)
  have hden : HasDerivAt (fun t : ℝ => ‖ξ + t • v‖ ^ 2) 0 0 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    have hv' : ⟪v, ξ⟫ = 0 := (real_inner_comm ξ v).trans hv
    simpa [hv, hv'] using HasDerivAt.inner ℝ hpath hpath
  have hquot : HasDerivAt (fun t : ℝ => 2 * (⟪ξ + t • v, y⟫ / ‖ξ + t • v‖ ^ 2))
      (2 * ⟪v, y⟫) 0 := by
    simpa [hξ] using (hnum.div hden (by simp [hξ])).const_mul 2
  have hmirξ : ⟪ξ, y⟫ = -(⟪ξ, z⟫) := by
    dsimp [y]
    rw [mirror_apply, inner_sub_right, real_inner_smul_right, hξξ, hξ]
    ring
  have hmirv : ⟪v, y⟫ = ⟪v, z⟫ := by
    have hv' : ⟪v, ξ⟫ = 0 := (real_inner_comm ξ v).trans hv
    simp [y, mirror_apply, inner_sub_right, real_inner_smul_right, hv']
  have h := (hquot.smul hpath).const_sub y
  simp only [zero_smul, add_zero, hξ, one_pow, div_one, hmirξ, hmirv] at h
  convert h using 1
  · funext t
    exact mirror_apply _ _
  · simp [turnVelocity, rankOne_def, innerSL_apply_apply]
    module

omit [FiniteDimensional ℝ E] in
/-- On a compact parameter set, a jointly continuous time derivative gives uniform convergence
of the one-sided slopes. -/
private theorem uniform_slopes {F : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hF : ∀ t : ℝ, ∀ z ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × E => F p.1 p.2) (t, z)) :
    TendstoUniformlyOn (fun t z => (F t z - F 0 z) / t) (fun z => deriv (F · z) 0)
      (𝓝[>] 0) K := by
  let D : ℝ × E → ℝ := fun p => fderiv ℝ (fun q : ℝ × E => F q.1 q.2) p (1, 0)
  have hd (t : ℝ) (z : E) (hz : z ∈ K) : HasDerivAt (F · z) (D (t, z)) t := by
    have hp : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) t := by
      simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact (((hF t z hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hp)
  have hD : ContinuousOn D (Icc (-1 : ℝ) 1 ×ˢ K) := by
    rintro ⟨t, z⟩ hz
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.continuousAt.comp
      ((hF t z hz.2).continuousAt_fderiv one_ne_zero) |>.continuousWithinAt
  have hUC := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hD)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hgap⟩ := hUC ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hδ)] with t ht z hz
  have hdt (s : ℝ) : DifferentiableAt ℝ (F · z) s := (hd s z hz).differentiableAt
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope (F · z) ht.1
    (fun s _ => (hdt s).continuousAt.continuousWithinAt)
    (fun s _ => (hdt s).differentiableWithinAt)
  rw [sub_zero] at heq
  rw [← heq, (hd 0 z hz).deriv, (hd c z hz).deriv]
  apply hgap (x := (0, z)) (y := (c, z))
  · exact ⟨by norm_num, hz⟩
  · exact ⟨⟨by linarith [hc.1], hc.2.le.trans ((lt_min_iff.1 ht.2).1.le)⟩, hz⟩
  · simp [Prod.dist_eq, Real.dist_eq, abs_of_nonpos (neg_nonpos.2 hc.1.le), hδ,
      hc.2.trans ((lt_min_iff.1 ht.2).2)]

set_option maxHeartbeats 600000 in
private theorem angular_approximation [Nontrivial E] {h φ : E → ℝ} {U : Set E}
    (hh : HarmonicOnNhd h (ball 0 1)) (hc : ContinuousOn h (closedBall 0 1))
    (hU : IsOpen U) (hS : sphere (0 : E) 1 ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (htrace : EqOn h φ (sphere (0 : E) 1)) {ξ v : E} (hξ : ‖ξ‖ = 1)
    (hv : ⟪ξ, v⟫ = 0) :
    ∃ (f : E → ℝ) (G : ℝ → E → ℝ),
      TendstoUniformlyOn G f (𝓝[>] 0) (closedBall 0 1) ∧
      (∀ k, HarmonicOnNhd (G k) (ball 0 1) ∧ ContinuousOn (G k) (closedBall 0 1)) ∧
      EqOn f (fun z => fderiv ℝ h z (turnVelocity ξ v z)) (ball 0 1) := by
  classical
  let A := turn ξ v
  let S := turnVelocity ξ v
  let d (g : E → ℝ) (z : E) := fderiv ℝ g z (S z)
  let f : E → ℝ := fun z => if z ∈ ball (0 : E) 1 then d h z else d φ z
  let G (t : ℝ) : E → ℝ := t⁻¹ • (h ∘ A t - h)
  have hg (t : ℝ) : HarmonicOnNhd (G t) (ball 0 1) ∧ ContinuousOn (G t) (closedBall 0 1) := by
    have ha : HarmonicOnNhd (h ∘ A t) (ball (0 : E) 1) :=
      (harmonic_isometry hh (A t)).mono (fun z hz => by
        change A t z ∈ ball (0 : E) 1
        rw [mem_ball_zero_iff, (A t).norm_map]
        exact mem_ball_zero_iff.1 hz)
    have hac : ContinuousOn (h ∘ A t) (closedBall (0 : E) 1) :=
      hc.comp (A t).continuous.continuousOn (fun z hz => by
        rw [mem_closedBall_zero_iff, (A t).norm_map]
        exact mem_closedBall_zero_iff.1 hz)
    exact ⟨(ha.sub hh).const_smul, (hac.sub hc).const_smul _⟩
  refine ⟨f, G, ?_, hg, fun z hz => if_pos hz⟩
  have hAc (t : ℝ) (z : E) (hz : z ∈ sphere (0 : E) 1) :
      A t z ∈ sphere (0 : E) 1 := by simpa only [mem_sphere_zero_iff_norm, (A t).norm_map] using hz
  have hder (g : E → ℝ) (z : E) (hz : DifferentiableAt ℝ g z) :
      HasDerivAt (fun t => g (A t z)) (d g z) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g z) (A 0 z) := by
      rw [turn_zero ξ v z]
      exact hz.hasFDerivAt
    exact hg'.comp_hasDerivAt 0 (turn_deriv hξ hv z)
  have hsphere : TendstoUniformlyOn G f (𝓝[>] (0 : ℝ)) (sphere 0 1) := by
    have hs := uniform_slopes (F := fun t z => φ (A t z)) (isCompact_sphere _ _)
      (fun t z hz => by
        have hmem := hS (hAc t z hz)
        exact ((hφ _ hmem).contDiffAt (hU.mem_nhds hmem)).comp (t, z)
          ((turn_smooth hξ hv).contDiffAt))
    rw [Metric.tendstoUniformlyOn_iff] at hs ⊢
    intro ε hε
    filter_upwards [hs ε hε] with t ht z hz
    have hzb : z ∉ ball (0 : E) 1 := fun hz' =>
      (mem_ball_zero_iff.1 hz').ne (mem_sphere_zero_iff_norm.1 hz)
    have hzU := hS hz
    have hzd := ((hφ z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    have hA0 : A 0 z = z := turn_zero ξ v z
    have hfz : f z = d φ z := if_neg hzb
    have htz := ht z hz
    rw [(hder φ z hzd).deriv] at htz
    change dist (d φ z) ((φ (A t z) - φ (A 0 z)) / t) < ε at htz
    rw [hA0, ← htrace hz, ← htrace (hAc t z hz), div_eq_inv_mul] at htz
    rw [hfz]
    exact htz
  have hpoint (z : E) (hz : z ∈ closedBall (0 : E) 1) :
      Tendsto (fun t => G t z) (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
    by_cases hzb : z ∈ ball (0 : E) 1
    · have hlim := (hder h z ((hh z hzb).1.differentiableAt two_ne_zero)).tendsto_slope_zero_right
      have hA0 : A 0 z = z := turn_zero ξ v z
      have hfz : f z = d h z := if_pos hzb
      rw [hfz]
      change Tendsto (fun t => t⁻¹ * (h (A t z) - h z)) (𝓝[>] (0 : ℝ)) (𝓝 (d h z))
      simpa only [zero_add, hA0, smul_eq_mul] using hlim
    · exact hsphere.tendsto_at (by rw [← closedBall_sdiff_ball]; exact ⟨hz, hzb⟩)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hb := Metric.tendstoUniformlyOn_iff.1 hsphere (ε / 4) (by positivity)
  filter_upwards [hb] with t ht z hz
  have hpair : ∀ᶠ s in 𝓝[>] (0 : ℝ), |G s z - G t z| ≤ ε / 2 := by
    filter_upwards [hb] with s hs
    apply ball_comparison ((hg s).1.sub (hg t).1) ((hg s).2.sub (hg t).2) _ z hz
    intro w hw
    have ht' := ht w hw
    have hs' := hs w hw
    change |G s w - G t w| ≤ ε / 2
    rw [show G s w - G t w = (G s w - f w) + (f w - G t w) by ring]
    apply (abs_add_le ..).trans
    rw [dist_comm, Real.dist_eq] at hs'
    rw [Real.dist_eq] at ht'
    linarith
  have hlim := le_of_tendsto ((hpoint z hz).sub_const (G t z)).abs hpair
  exact (by simpa only [Real.dist_eq] using hlim.trans_lt (by linarith : ε / 2 < ε))

omit [FiniteDimensional ℝ E] in
private theorem radial_eventually {ξ : E} (hξ : ‖ξ‖ = 1) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, r • ξ ∈ ball (0 : E) 1 := by
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hξ] using hr.2

set_option maxHeartbeats 600000 in
private theorem angular_hessian_limit [Nontrivial E] {h φ : E → ℝ} {U : Set E}
    (hh : HarmonicOnNhd h (ball 0 1)) (hc : ContinuousOn h (closedBall 0 1))
    (hU : IsOpen U) (hS : sphere (0 : E) 1 ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (htrace : EqOn h φ (sphere (0 : E) 1)) {ξ v : E} (hξ : ‖ξ‖ = 1)
    (hv : ⟪ξ, v⟫ = 0) (w : E) :
    Tendsto (fun r : ℝ => (1 - r) * H h (r • ξ) w v) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨f, G, hu, hg, he⟩ := angular_approximation hh hc hU hS hφ htrace hξ hv
  let S := turnVelocity ξ v
  let g : E → ℝ := fun z => fderiv ℝ h z (S z)
  have he' (z : E) (hz : z ∈ ball (0 : E) 1) : f =ᶠ[𝓝 z] g :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun _ hz' => he hz'
  have hg' (z : E) (hz : z ∈ ball (0 : E) 1) :
      HasFDerivAt g ((fderiv ℝ h z).comp S + (H h z).flip (S z)) z := by
    have hd := ((hh z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.clm_apply S.hasFDerivAt
  have hf : DifferentiableOn ℝ f (ball 0 1) := by
    intro z hz
    exact ((hg' z hz).congr_of_eventuallyEq (he' z hz)).differentiableAt.differentiableWithinAt
  have h₁ := scaled_gradient hu (Eventually.of_forall hg) hf hξ w
  have hconst : TendstoUniformlyOn (fun _ : Unit => h) h (pure ()) (closedBall 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by rwa [dist_self]
  have h₂ := scaled_gradient hconst (Eventually.of_forall fun _ => ⟨hh, hc⟩)
    (fun z hz => ((hh z hz).1.differentiableAt two_ne_zero).differentiableWithinAt) hξ (S w)
  have hr : Tendsto (fun r : ℝ => 2 * r) (𝓝[<] 1) (𝓝 (2 : ℝ)) := by
    simpa using (continuousAt_id.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))).const_mul (2 : ℝ)
  have hl := (h₁.sub h₂).div hr (by norm_num : (2 : ℝ) ≠ 0)
  rw [sub_self, zero_div] at hl
  apply hl.congr'
  filter_upwards [radial_eventually hξ, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hrb hr'
  have hv' : ⟪v, ξ⟫ = 0 := (real_inner_comm ξ v).trans hv
  have hSx : S (r • ξ) = (2 * r) • v := by
    simp [S, turnVelocity, rankOne_def, innerSL_apply_apply, hξ, hv', smul_smul, mul_comm]
  change ((1 - r) * fderiv ℝ f (r • ξ) w - (1 - r) * fderiv ℝ h (r • ξ) (S w)) /
      (2 * r) = _
  rw [(he' _ hrb).fderiv_eq, (hg' _ hrb).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hSx]
  change ((1 - r) * (fderiv ℝ h (r • ξ) (S w) + H h (r • ξ) w ((2 * r) • v)) -
    (1 - r) * fderiv ℝ h (r • ξ) (S w)) / (2 * r) = _
  rw [map_smul, smul_eq_mul]
  field_simp [hr'.1.ne']
  ring

set_option maxHeartbeats 600000 in
private theorem all_hessian_limits [Nontrivial E] {h : E → ℝ} {ξ : E} (hξ : ‖ξ‖ = 1)
    (hh : HarmonicOnNhd h (ball 0 1))
    (ht : ∀ v : E, ⟪ξ, v⟫ = 0 → ∀ w : E,
      Tendsto (fun r : ℝ => (1 - r) * H h (r • ξ) w v) (𝓝[<] 1) (𝓝 0)) (w v : E) :
    Tendsto (fun r : ℝ => (1 - r) * H h (r • ξ) w v) (𝓝[<] 1) (𝓝 0) := by
  let T (u : E) : E := u - ⟪ξ, u⟫ • ξ
  have hT (u : E) : ⟪ξ, T u⟫ = 0 := by
    simp [T, inner_sub_right, real_inner_smul_right, hξ]
  let F (u z : E) (r : ℝ) := (1 - r) * H h (r • ξ) u z
  have hsym (u z : E) : F u z =ᶠ[𝓝[<] 1] F z u := by
    filter_upwards [radial_eventually hξ] with r hr
    change (1 - r) * H h (r • ξ) u z = (1 - r) * H h (r • ξ) z u
    rw [show H h (r • ξ) u z = H h (r • ξ) z u from
      ((hh _ hr).1.isSymmSndFDerivAt (by simp)).eq u z]
  have hexp (u z : E) (r : ℝ) : F u z r = F u (T z) r + ⟪ξ, z⟫ * F (T u) ξ r +
      (⟪ξ, u⟫ * ⟪ξ, z⟫) * F ξ ξ r := by
    have hsplit (k : E) : T k + ⟪ξ, k⟫ • ξ = k := sub_add_cancel _ _
    have hsplit₂ : H h (r • ξ) u z =
        H h (r • ξ) u (T z) + ⟪ξ, z⟫ * H h (r • ξ) u ξ := by
      nth_rw 1 [← hsplit z]
      simp only [map_add, map_smul, smul_eq_mul]
    have hsplit₁ : H h (r • ξ) u ξ =
        H h (r • ξ) (T u) ξ + ⟪ξ, u⟫ * H h (r • ξ) ξ ξ := by
      nth_rw 1 [← hsplit u]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    dsimp [F]
    rw [hsplit₂, hsplit₁]
    ring
  have hterm (u z : E) : Tendsto (fun r => F u (T z) r + ⟪ξ, z⟫ * F (T u) ξ r)
      (𝓝[<] 1) (𝓝 0) := by
    have h := (ht (T u) (hT u) ξ).congr' (hsym ξ (T u))
    simpa using (ht (T z) (hT z) u).add (h.const_mul ⟪ξ, z⟫)
  let b := stdOrthonormalBasis ℝ E
  have hsum : ∑ i, ⟪ξ, b i⟫ * ⟪ξ, b i⟫ = 1 := by
    simp_rw [← pow_two, b.sum_sq_inner_left, hξ, one_pow]
  have htrace : F ξ ξ =ᶠ[𝓝[<] 1]
      (fun r => -(∑ i, (F (b i) (T (b i)) r + ⟪ξ, b i⟫ * F (T (b i)) ξ r))) := by
    filter_upwards [radial_eventually hξ] with r hr
    have hz : ∑ i, F (b i) (b i) r = 0 := by
      dsimp [F]
      rw [← Finset.mul_sum, ← lap_eq b, (hh _ hr).2.eq_of_nhds]
      simp
    simp_rw [hexp (b _) (b _) r] at hz
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hz
    linarith
  have hrad : Tendsto (F ξ ξ) (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_finsetSum Finset.univ (fun i _ => hterm (b i) (b i))).neg
    simpa using h.congr' htrace.symm
  have h := (hterm w v).add (hrad.const_mul (⟪ξ, w⟫ * ⟪ξ, v⟫))
  simpa using h.congr' (Eventually.of_forall fun r => (hexp w v r).symm)

private theorem partial_eq {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ContDiffAt ℝ 2 h x) (i j : Fin n) :
    OMA.S_mo_495413.partialDeriv i (OMA.S_mo_495413.partialDeriv j h) x =
      H h x (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  unfold OMA.S_mo_495413.partialDeriv H
  simp only [EuclideanSpace.basisFun_apply]
  have hd := (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hder := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
    x hd.hasFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    hder.fderiv

end OMA.Mo495413

open OMA.S_mo_495413 OMA.Mo495413 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495413.main) := by
  rintro ⟨n, hn, h, φ, ξ, i, j, hh, hc, ⟨U, hU, hS, hφ⟩, htrace, hξ, hno⟩
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin n)))
  have hξ' : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ
  have hd (z : E) (hz : z ∈ ball (0 : E) 1) : ContDiffAt ℝ 2 h z :=
    (hh.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)
  have hh' : HarmonicOnNhd h (ball (0 : E) 1) := by
    intro z hz
    refine ⟨hd z hz, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [lap_eq (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp_rw [← partial_eq h y (hd y hy)]
    exact hh.2 y hy
  have ht := all_hessian_limits hξ' hh'
    (fun v hv w => angular_hessian_limit hh' hc hU hS hφ htrace hξ' hv w)
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  have hr : Tendsto (fun r : ℝ => 1 + r) (𝓝[<] 1) (𝓝 (2 : ℝ)) := by
    have hcont : Continuous (fun r : ℝ => 1 + r) := by fun_prop
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      (hcont.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
  apply hno
  refine ⟨0, ?_⟩
  have hm := ht.mul hr
  rw [zero_mul] at hm
  apply hm.congr'
  filter_upwards [radial_eventually hξ'] with r hr'
  rw [partial_eq h _ (hd _ hr')]
  ring
