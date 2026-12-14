import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H1_R1

/-!
Complete proof of OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1.H1:
Sharp Cartan-Hadamard Riemannian isoperimetric inequality for all open and closed geodesic balls
(G-ellipsoids) of all spatially constant positive-definite metrics on R^n (2 <= n <= 4).

Proof architecture:
1. Spectral square-root linear isomorphism T : Vector n ≃ₗ[ℝ] Vector n constructed from the
   orthonormal eigenvector basis and positive eigenvalues of G, satisfying
   ‖T u‖ ^ 2 = metricPair g x_0 u u and det(T.symm) = (sqrt(det G))⁻¹.
2. Exact Riemannian volume formula metricVolume g A = R ^ n * volume (ball 0 1) for both open and
   closed G-balls, together with volume-a.e. equivalence A_open =ᵐ[volume] A_closed via vanishing
   Haar measure of the Euclidean sphere, yielding invariance of both metricVolume and perimeter.
3. Calibration by smooth compactly-supported cutoff radial vector fields
   X_ε(x) = (c(Q(x)) / (R + ε)) • (x - x_0) where Q(x) = metricPair g x_0 (x - x_0) (x - x_0)
   and c is a smooth 1D bump equal to 1 on [0, R^2] and supported in (- (R + ε)^2, (R + ε)^2).
4. Passage to the limit ε -> 0+ along ε_k = 1 / (k + 1) and raising the sharp perimeter bound
   n * R ^ (n - 1) * vB <= perimeter g A to the n-th power.
-/

open MeasureTheory OMA.S_wp_cartan_hadamard_conjecture
open scoped BigOperators ContDiff ENNReal

private lemma fin_prod_sqrt {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

private noncomputable def diagLinearEquiv {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  { Matrix.toLin' (Matrix.diagonal d) with
    invFun := Matrix.toLin' (Matrix.diagonal fun i => (d i)⁻¹)
    left_inv := fun v => by
      ext i
      simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (hd i)]
    right_inv := fun v => by
      ext i
      simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hd i)] }

private noncomputable def spectralSqrtEquiv {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) : Vector n ≃ₗ[ℝ] Vector n :=
  let b := hG.1.eigenvectorBasis
  let ϕ : Vector n ≃ₗ[ℝ] (Fin n → ℝ) :=
    b.repr.toLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let D := diagLinearEquiv (fun i => Real.sqrt (hG.1.eigenvalues i))
    (fun i => (Real.sqrt_pos.mpr (hG.eigenvalues_pos i)).ne')
  ϕ.trans (D.trans ϕ.symm)

private lemma spectralSqrtEquiv_norm_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) (u : Vector n) :
    ‖spectralSqrtEquiv G hG u‖ ^ 2 = ∑ i, ∑ j, u i * G i j * u j := by
  set hHerm := hG.1
  set b := hHerm.eigenvectorBasis
  set ev := hHerm.eigenvalues
  have hnorm : ‖spectralSqrtEquiv G hG u‖ ^ 2 = ∑ i, ev i * ((b.repr u) i) ^ 2 := by
    have hTu : spectralSqrtEquiv G hG u =
        b.repr.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun i => Real.sqrt (ev i) * (b.repr u) i)) := by
      simp [spectralSqrtEquiv, diagLinearEquiv, Matrix.toLin'_apply, b, ev]
      ext i
      simp [Matrix.mulVec_diagonal]
    rw [hTu, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖Real.sqrt (ev i) * (b.repr u) i‖ ^ 2 = ev i * ((b.repr u) i) ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hG.eigenvalues_pos i).le]
  have hquad : (∑ i, ∑ j, u i * G i j * u j) =
      inner ℝ u (WithLp.toLp 2 (G.mulVec u.ofLp)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmul : WithLp.toLp 2 (G.mulVec u.ofLp) =
      ∑ j, ((b.repr u) j * ev j) • b j := by
    have hu_ofLp : u.ofLp = ∑ j, (b.repr u) j • (b j).ofLp := by
      have hu := (b.sum_repr u).symm
      ext k
      conv_lhs => rw [hu]
      simp
    have hmv : G.mulVec u.ofLp = ∑ j, (b.repr u) j • (ev j • (b j).ofLp) := by
      rw [hu_ofLp]
      change Matrix.mulVecLin G (∑ j, (b.repr u) j • (b j).ofLp) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Matrix.mulVecLin_apply, hHerm.mulVec_eigenvectorBasis]
    ext k
    rw [hmv]
    simp [mul_assoc]
  rw [hnorm, hquad, hmul, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  have hrepr : inner ℝ u (b j) = (b.repr u) j := by
    have hcs := inner_conj_symm (𝕜 := ℝ) (b j) u
    rw [conj_trivial] at hcs
    rw [hcs, b.repr_apply_apply]
  rw [hrepr]
  ring

private lemma spectralSqrtEquiv_symm_det {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosDef) :
    LinearMap.det (spectralSqrtEquiv G hG).symm.toLinearMap = (Real.sqrt G.det)⁻¹ := by
  set hHerm := hG.1
  set b := hHerm.eigenvectorBasis
  set ev := hHerm.eigenvalues
  let ϕ : Vector n ≃ₗ[ℝ] (Fin n → ℝ) :=
    b.repr.toLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let D := diagLinearEquiv (fun i => Real.sqrt (ev i))
    (fun i => (Real.sqrt_pos.mpr (hG.eigenvalues_pos i)).ne')
  have hconj : (spectralSqrtEquiv G hG).symm.toLinearMap =
      ϕ.symm.toLinearMap ∘ₗ D.symm.toLinearMap ∘ₗ (ϕ.symm).symm.toLinearMap := by
    ext u
    rfl
  have hD_symm : D.symm.toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun i => (Real.sqrt (ev i))⁻¹) := by
    ext v i
    rfl
  have hdet_G : G.det = ∏ i, ev i := by
    simpa using hHerm.det_eq_prod_eigenvalues
  rw [hconj, LinearMap.det_conj D.symm.toLinearMap ϕ.symm, hD_symm,
    LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_inv_distrib,
    fin_prod_sqrt Finset.univ ev (fun i _ => (hG.eigenvalues_pos i).le), hdet_G]

private lemma metricVolume_congr_ae' {n : ℕ} (g : MetricTensor n)
    {A B : Set (Vector n)} (hAB : A =ᵐ[volume] B) :
    metricVolume g A = metricVolume g B := by
  unfold metricVolume
  rw [Measure.restrict_congr_set hAB]

private lemma perimeter_congr_ae' {n : ℕ} (g : MetricTensor n)
    {A B : Set (Vector n)} (hAB : A =ᵐ[volume] B) :
    perimeter g A = perimeter g B := by
  unfold perimeter
  congr 1
  ext r
  refine exists_congr fun X => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Measure.restrict_congr_set hAB]

private lemma gBall_open_isoperimetric {n : ℕ} (g : MetricTensor n) (hn2 : 2 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℝ) (hg : ∀ x, g.tensor x = G)
    (x₀ : Vector n) (R : ℝ) (hR : 0 < R) :
    let A_open : Set (Vector n) :=
      {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2}
    let A_closed : Set (Vector n) :=
      {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2}
    A_open =ᵐ[volume] A_closed ∧
    (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
      metricVolume g A_open ^ (n - 1) ≤ perimeter g A_open ^ n := by
  dsimp only
  set A_open : Set (Vector n) :=
    {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2}
  set A_closed : Set (Vector n) :=
    {x : Vector n | metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2}
  have hG : G.PosDef := hg x₀ ▸ g.posDef x₀
  set T := spectralSqrtEquiv G hG
  set Q : Vector n → ℝ := fun x => metricPair g x₀ (x - x₀) (x - x₀)
  have hmp_eq : ∀ u : Vector n, metricPair g x₀ u u = ‖T u‖ ^ 2 := by
    intro u
    rw [spectralSqrtEquiv_norm_sq G hG u]
    unfold metricPair
    simp [hg x₀]
  have hQ_eq : ∀ x : Vector n, Q x = ‖T (x - x₀)‖ ^ 2 := fun x => hmp_eq (x - x₀)
  have hQ_nonneg : ∀ x : Vector n, 0 ≤ Q x := fun x => by
    rw [hQ_eq x]
    exact sq_nonneg _
  have hA_open_pre : A_open =
      (fun x : Vector n => x + -x₀) ⁻¹' (T ⁻¹' Metric.ball (0 : Vector n) R) := by
    ext x
    change metricPair g x₀ (x - x₀) (x - x₀) < R ^ 2 ↔
      T (x + -x₀) ∈ Metric.ball (0 : Vector n) R
    rw [Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg, hmp_eq (x - x₀)]
    exact sq_lt_sq₀ (norm_nonneg _) hR.le
  have hA_closed_pre : A_closed =
      (fun x : Vector n => x + -x₀) ⁻¹' (T ⁻¹' Metric.closedBall (0 : Vector n) R) := by
    ext x
    change metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2 ↔
      T (x + -x₀) ∈ Metric.closedBall (0 : Vector n) R
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg, hmp_eq (x - x₀)]
    exact sq_le_sq₀ (norm_nonneg _) hR.le
  have hdiff_pre : A_closed \ A_open =
      (fun x : Vector n => x + -x₀) ⁻¹' (T ⁻¹' Metric.sphere (0 : Vector n) R) := by
    ext x
    rw [hA_closed_pre, hA_open_pre]
    change (T (x + -x₀) ∈ Metric.closedBall (0 : Vector n) R ∧
      ¬ T (x + -x₀) ∈ Metric.ball (0 : Vector n) R) ↔
      T (x + -x₀) ∈ Metric.sphere (0 : Vector n) R
    simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
      dist_zero_right, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  have i₀ : Fin n := ⟨0, by omega⟩
  have : Nontrivial (Vector n) :=
    ⟨⟨0, EuclideanSpace.single i₀ 1, fun h => by
      simpa using congr_arg (fun v : Vector n => v i₀) h⟩⟩
  have hae : A_open =ᵐ[volume] A_closed := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : A_open ⊆ A_closed := by
        intro x hx
        show metricPair g x₀ (x - x₀) (x - x₀) ≤ R ^ 2
        exact le_of_lt hx
      simp [Set.sdiff_eq_empty.mpr hsub]
    · rw [hdiff_pre, measure_preimage_add_right,
        Measure.addHaar_preimage_linearEquiv volume T,
        Measure.addHaar_sphere volume (0 : Vector n) R, mul_zero]
  refine ⟨hae, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hG.det_pos
  have hdet_abs : |LinearMap.det T.symm.toLinearMap| = (Real.sqrt G.det)⁻¹ := by
    rw [spectralSqrtEquiv_symm_det G hG, abs_of_pos (inv_pos.mpr hsqrt_pos)]
  set vB : ℝ≥0∞ := volume (Metric.ball (0 : Vector n) 1)
  have hball_vol : volume (Metric.ball (0 : Vector n) R) = ENNReal.ofReal R ^ n * vB := by
    have hR1 : Metric.ball (0 : Vector n) R = Metric.ball (0 : Vector n) (R * 1) := by
      rw [mul_one]
    rw [hR1, Measure.addHaar_ball_mul_of_pos volume (0 : Vector n) hR 1,
      finrank_euclideanSpace_fin, ENNReal.ofReal_pow hR.le]
  have hvol_open : volume A_open =
      ENNReal.ofReal ((Real.sqrt G.det)⁻¹) * (ENNReal.ofReal R ^ n * vB) := by
    rw [hA_open_pre, measure_preimage_add_right,
      Measure.addHaar_preimage_linearEquiv volume T, hdet_abs, hball_vol]
  have hvd : ∀ x : Vector n, volumeDensity g x = Real.sqrt G.det := by
    intro x
    unfold volumeDensity
    rw [hg x]
  have hmvol_open : metricVolume g A_open = ENNReal.ofReal R ^ n * vB := by
    unfold metricVolume
    simp only [hvd, setLIntegral_const, hvol_open, ← mul_assoc]
    rw [← ENNReal.ofReal_mul hsqrt_pos.le, mul_inv_cancel₀ hsqrt_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hvB_ne_top : vB ≠ ⊤ := measure_ball_lt_top.ne
  have hRn_ne_top : ENNReal.ofReal R ^ n ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hM_ne_top : ENNReal.ofReal R ^ n * vB ≠ ⊤ :=
    ENNReal.mul_ne_top hRn_ne_top hvB_ne_top
  have hvol_ne_top : volume A_open ≠ ⊤ := by
    rw [hvol_open]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_ne_top
  have hQ_smooth : ContDiff ℝ ∞ Q := by
    unfold Q metricPair
    have hcoord : ∀ k : Fin n, ContDiff ℝ ∞ (fun x : Vector n => (x - x₀) k) := by
      intro k
      let pk : Vector n →L[ℝ] ℝ := EuclideanSpace.proj k
      exact pk.contDiff.comp (contDiff_id.sub contDiff_const)
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hcoord i).mul contDiff_const).mul (hcoord j)
  have hA_open_isOpen : IsOpen A_open :=
    isOpen_lt hQ_smooth.continuous continuous_const
  have hperim_eps : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal ((n : ℝ) / (R + ε)) * (ENNReal.ofReal R ^ n * vB) ≤
        perimeter g A_open := by
    intro ε hε
    have hRε : 0 < R + ε := by linarith
    let c : ContDiffBump (0 : ℝ) :=
      ⟨R ^ 2, (R + ε) ^ 2, sq_pos_of_pos hR, by nlinarith⟩
    let X : Vector n → Vector n := fun x => (c (Q x) / (R + ε)) • (x - x₀)
    have hX_smooth : ContDiff ℝ ∞ X :=
      (((c.contDiff (n := ⊤)).comp hQ_smooth).div_const (R + ε)).smul
        (contDiff_id.sub contDiff_const)
    have hX_supp : HasCompactSupport X := by
      let K : Set (Vector n) :=
        (fun y : Vector n => y + x₀) ''
          (T.symm '' Metric.closedBall (0 : Vector n) (R + ε))
      have hK_compact : IsCompact K :=
        ((isCompact_closedBall (0 : Vector n) (R + ε)).image
          T.symm.toLinearMap.continuous_of_finiteDimensional).image
          (continuous_id.add continuous_const)
      refine HasCompactSupport.intro hK_compact fun x hx => ?_
      have hQ_gt : (R + ε) ^ 2 < Q x := by
        by_contra hnot
        have hle : Q x ≤ (R + ε) ^ 2 := le_of_not_gt hnot
        rw [hQ_eq x] at hle
        have hnorm_le : ‖T (x - x₀)‖ ≤ R + ε :=
          (sq_le_sq₀ (norm_nonneg _) hRε.le).mp hle
        refine hx ⟨T.symm (T (x - x₀)), ⟨T (x - x₀), ?_, rfl⟩, ?_⟩
        · simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
        · simp
      have hc0 : c (Q x) = 0 := by
        apply c.zero_of_le_dist
        simp only [c, Real.dist_eq, sub_zero, abs_of_nonneg (hQ_nonneg x)]
        exact hQ_gt.le
      simp [X, hc0]
    have hX_norm : ∀ x : Vector n, metricPair g x (X x) (X x) ≤ 1 := by
      intro x
      have hgx : metricPair g x (X x) (X x) = metricPair g x₀ (X x) (X x) := by
        unfold metricPair
        simp [hg x, hg x₀]
      rw [hgx, hmp_eq (X x)]
      have hTX : T (X x) = (c (Q x) / (R + ε)) • T (x - x₀) := by
        simp [X, map_smul]
      rw [hTX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← hQ_eq x]
      by_cases hQ_le : Q x ≤ (R + ε) ^ 2
      · have hc_nn : 0 ≤ c (Q x) := c.nonneg
        have hc_le : c (Q x) ≤ 1 := c.le_one
        have hc_sq : c (Q x) ^ 2 ≤ 1 := by nlinarith
        have hprod : c (Q x) ^ 2 * Q x ≤ (R + ε) ^ 2 := by
          calc
            c (Q x) ^ 2 * Q x ≤ 1 * Q x :=
              mul_le_mul_of_nonneg_right hc_sq (hQ_nonneg x)
            _ = Q x := one_mul _
            _ ≤ (R + ε) ^ 2 := hQ_le
        rw [div_pow, div_mul_eq_mul_div]
        exact (div_le_one (sq_pos_of_pos hRε)).mpr hprod
      · have hQ_gt : (R + ε) ^ 2 < Q x := lt_of_not_ge hQ_le
        have hc0 : c (Q x) = 0 := by
          apply c.zero_of_le_dist
          simp only [c, Real.dist_eq, sub_zero, abs_of_nonneg (hQ_nonneg x)]
          exact hQ_gt.le
        simp [hc0]
    have hdiv_on : ∀ x ∈ A_open,
        (∑ i : Fin n, coordinateDerivative i (fun y => volumeDensity g y * X y i) x) =
          (n : ℝ) * (Real.sqrt G.det / (R + ε)) := by
      intro x hx
      have hsum_congr : ∀ i : Fin n,
          coordinateDerivative i (fun y => volumeDensity g y * X y i) x =
            Real.sqrt G.det / (R + ε) := by
        intro i
        let Λ : Vector n →L[ℝ] ℝ := (Real.sqrt G.det / (R + ε)) • EuclideanSpace.proj i
        let L : Vector n → ℝ := fun y => Λ y - (Real.sqrt G.det / (R + ε)) * x₀ i
        have hev : (fun y : Vector n => volumeDensity g y * X y i) =ᶠ[nhds x] L := by
          refine Filter.eventuallyEq_of_mem (hA_open_isOpen.mem_nhds hx) fun y hy => ?_
          have hc1 : c (Q y) = 1 := by
            apply c.one_of_mem_closedBall
            simp only [c, Metric.mem_closedBall, Real.dist_eq, sub_zero,
              abs_of_nonneg (hQ_nonneg y)]
            exact le_of_lt hy
          simp only [L, Λ, X, hvd y, hc1, smul_apply,
            EuclideanSpace.coe_proj, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          ring
        unfold coordinateDerivative
        rw [hev.fderiv_eq,
          (Λ.hasFDerivAt.sub_const ((Real.sqrt G.det / (R + ε)) * x₀ i)).fderiv]
        simp [Λ]
      simp [hsum_congr]
    have hint : (∫ x in A_open,
          ∑ i : Fin n, coordinateDerivative i (fun y => volumeDensity g y * X y i) x) =
        (volume A_open).toReal * ((n : ℝ) * (Real.sqrt G.det / (R + ε))) := by
      rw [setIntegral_congr_fun hA_open_isOpen.measurableSet hdiv_on,
        setIntegral_const, Measure.real_def, smul_eq_mul]
    have hr_eq : ENNReal.ofReal ((n : ℝ) / (R + ε)) * (ENNReal.ofReal R ^ n * vB) =
        ENNReal.ofReal (∫ x in A_open,
          ∑ i : Fin n, coordinateDerivative i (fun y => volumeDensity g y * X y i) x) := by
      rw [hint, show (n : ℝ) * (Real.sqrt G.det / (R + ε)) =
          Real.sqrt G.det * ((n : ℝ) / (R + ε)) by ring,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hvol_ne_top,
        ENNReal.ofReal_mul hsqrt_pos.le, hvol_open]
      calc
        ENNReal.ofReal ((n : ℝ) / (R + ε)) * (ENNReal.ofReal R ^ n * vB)
            = (ENNReal.ofReal ((Real.sqrt G.det)⁻¹) * ENNReal.ofReal (Real.sqrt G.det)) *
                (ENNReal.ofReal ((n : ℝ) / (R + ε)) * (ENNReal.ofReal R ^ n * vB)) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le),
                inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal ((Real.sqrt G.det)⁻¹) * (ENNReal.ofReal R ^ n * vB) *
              (ENNReal.ofReal (Real.sqrt G.det) * ENNReal.ofReal ((n : ℝ) / (R + ε))) := by
              ring
    unfold perimeter
    exact le_sSup ⟨X, hX_smooth, hX_supp, hX_norm, hr_eq⟩
  have htend_real : Filter.Tendsto
      (fun k : ℕ => (n : ℝ) / (R + 1 / ((k : ℝ) + 1)))
      Filter.atTop (nhds ((n : ℝ) / R)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => R + 1 / ((k : ℝ) + 1))
        Filter.atTop (nhds (R + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact tendsto_const_nhds.div h1 hR.ne'
  have htend : Filter.Tendsto
      (fun k : ℕ =>
        ENNReal.ofReal ((n : ℝ) / (R + 1 / ((k : ℝ) + 1))) * (ENNReal.ofReal R ^ n * vB))
      Filter.atTop
      (nhds (ENNReal.ofReal ((n : ℝ) / R) * (ENNReal.ofReal R ^ n * vB))) :=
    ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real)
      (Or.inr hM_ne_top)
  have hperim_lim :
      ENNReal.ofReal ((n : ℝ) / R) * (ENNReal.ofReal R ^ n * vB) ≤ perimeter g A_open :=
    le_of_tendsto' htend fun k => hperim_eps (1 / ((k : ℝ) + 1)) (by positivity)
  have hn_succ : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
  have hlhs_simp :
      ENNReal.ofReal ((n : ℝ) / R) * (ENNReal.ofReal R ^ n * vB) =
        (n : ℝ≥0∞) * ENNReal.ofReal R ^ (n - 1) * vB := by
    have hpow : ENNReal.ofReal R ^ n = ENNReal.ofReal R * ENNReal.ofReal R ^ (n - 1) := by
      conv_lhs => rw [hn_succ, pow_succ']
    rw [hpow, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg n) hR.le),
      div_mul_cancel₀ _ hR.ne', ENNReal.ofReal_natCast]
  rw [hlhs_simp] at hperim_lim
  have hpow_le : ((n : ℝ≥0∞) * ENNReal.ofReal R ^ (n - 1) * vB) ^ n ≤ perimeter g A_open ^ n :=
    pow_le_pow_left' hperim_lim n
  have hpow_id : ((n : ℝ≥0∞) * ENNReal.ofReal R ^ (n - 1) * vB) ^ n =
      (n : ℝ≥0∞) ^ n * vB * (ENNReal.ofReal R ^ n * vB) ^ (n - 1) := by
    have hvB_pow : vB ^ n = vB * vB ^ (n - 1) := by
      conv_lhs => rw [hn_succ, pow_succ']
    have hr_pow : (ENNReal.ofReal R ^ (n - 1)) ^ n = (ENNReal.ofReal R ^ n) ^ (n - 1) := by
      rw [← pow_mul, mul_comm (n - 1) n, pow_mul]
    rw [mul_pow, mul_pow, hr_pow, hvB_pow, mul_pow]
    ring
  rw [hmvol_open, ← hpow_id]
  exact hpow_le

theorem OMA.solution : OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1.H1 := by
  intro n g hn2 _hn4 ⟨G, hg⟩ A ⟨x₀, R, hR, hA⟩
  obtain ⟨hae, hopen⟩ := gBall_open_isoperimetric g hn2 G hg x₀ R hR
  rcases hA with rfl | rfl
  · exact hopen
  · rw [← metricVolume_congr_ae' g hae, ← perimeter_congr_ae' g hae]
    exact hopen
