import OMAStatements.S_mo_466328
/- References:
Ruy and Christian Remling, MathOverflow question 466328 and its comments, 2024. https://mathoverflow.net/questions/466328
V. Bargmann, On Unitary Ray Representations of Continuous Groups, 1954. https://doi.org/10.2307/1969831
-/

open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace

namespace OMA.MO466328

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def rank (x y : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ x y

@[simp] theorem rank_apply (x y z : H) : rank x y z = inner ℂ y z • x :=
  InnerProductSpace.rankOne_apply x y z

theorem end_mul (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl

theorem end_one (x : H) : (1 : H →L[ℂ] H) x = x := rfl

theorem star_rank (x y : H) : star (rank x y) = rank y x := by
  ext z
  apply ext_inner_right ℂ
  intro w
  rw [star_eq_adjoint, adjoint_inner_left, rank_apply, rank_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

theorem rank_mul (x y z w : H) :
    rank x y * rank z w = inner ℂ y z • rank x w := by
  ext v
  simp only [end_mul, rank_apply, inner_smul_right, smul_apply, smul_smul]
  rw [mul_comm]

theorem mul_rank (A : H →L[ℂ] H) (x y : H) :
    A * rank x y = rank (A x) y := by
  ext z
  simp only [end_mul, rank_apply, map_smul]

theorem unitary_of_inner_surjective {V : H →L[ℂ] H}
    (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    (hs : Function.Surjective V) : V ∈ unitary (H →L[ℂ] H) := by
  have hleft : star V * V = 1 := by
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [end_mul, end_one, star_eq_adjoint, adjoint_inner_left, hV]
  refine ⟨hleft, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := hs x
  have eq := DFunLike.congr_fun hleft y
  change star V (V y) = y at eq
  change V (star V (V y)) = V y
  rw [eq]

theorem preserve_inner_of_unitary {V : H →L[ℂ] H}
    (hV : V ∈ unitary (H →L[ℂ] H)) (x y : H) :
    inner ℂ (V x) (V y) = inner ℂ x y := by
  rw [← adjoint_inner_left, ← star_eq_adjoint, ← end_mul,
    Unitary.star_mul_self_of_mem hV, end_one]

theorem norm_of_inner {x y : H} (h : inner ℂ x x = inner ℂ y y) :
    ‖x‖ = ‖y‖ := by
  have h' := congrArg Complex.re h
  change RCLike.re (inner ℂ x x) = RCLike.re (inner ℂ y y) at h'
  rw [inner_self_eq_norm_mul_norm, inner_self_eq_norm_mul_norm] at h'
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem norm_apply_unitary {V : H →L[ℂ] H}
    (hV : V ∈ unitary (H →L[ℂ] H)) (x : H) : ‖V x‖ = ‖x‖ :=
  norm_of_inner (preserve_inner_of_unitary hV x x)

theorem inner_projection_eq_norm_sq (P : H →L[ℂ] H) (e : H)
    (hp : P * P = P) (hs : star P = P) :
    inner ℂ (P e) e = (‖P e‖ : ℂ)^2 := by
  calc
    _ = inner ℂ (P e) (P e) := by
      rw [← adjoint_inner_left P e (P e), ← star_eq_adjoint, hs, ← end_mul, hp]
    _ = _ := inner_self_eq_norm_sq_to_K _

noncomputable def spatialMap
    (σ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ : H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => σ (rank x e) ξ
      map_add' := fun x y => by
        have h : rank (x + y) e = rank x e + rank y e := by
          ext z
          simp only [rank_apply, add_apply, smul_add]
        rw [h, map_add, add_apply]
      map_smul' := fun c x => by
        have h : rank (c • x) e = c • rank x e := by
          ext z
          simp only [rank_apply, smul_apply, smul_smul]
          rw [mul_comm]
        simpa only [RingHom.id_apply, h, map_smul, smul_apply] }
    (‖ξ‖ * ‖e‖) (fun x => by
      change ‖σ (rank x e) ξ‖ ≤ _
      have hr : ‖rank x e‖ ≤ ‖e‖ * ‖x‖ := by
        apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        intro z
        simp only [rank_apply, norm_smul]
        calc
          _ ≤ (‖e‖ * ‖z‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) e z) (norm_nonneg _)
          _ = _ := by ring
      calc
        _ ≤ ‖σ (rank x e)‖ * ‖ξ‖ := le_opNorm _ _
        _ = ‖rank x e‖ * ‖ξ‖ := by rw [(StarAlgEquiv.isometry σ).norm_map_of_map_zero (map_zero σ)]
        _ ≤ (‖e‖ * ‖x‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
        _ = _ := by ring)

@[simp] theorem spatialMap_apply
    (σ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ x : H) :
    spatialMap σ e ξ x = σ (rank x e) ξ := by
  rfl

theorem spatialMap_intertwines
    (σ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ : H) (A : H →L[ℂ] H) :
    spatialMap σ e ξ * A = σ A * spatialMap σ e ξ := by
  ext x
  change σ (rank (A x) e) ξ = (σ A * σ (rank x e)) ξ
  rw [← map_mul, mul_rank]

theorem automorphism_star
    (σ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    σ (star A) = star (σ A) :=
  @map_star _ (H →L[ℂ] H) (H →L[ℂ] H) _ _ _ _ σ A

theorem spatialMap_unitary
    (σ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ : H)
    (hξ : inner ℂ ξ ξ = 1) (hp : σ (rank e e) ξ = ξ) :
    spatialMap σ e ξ ∈ unitary (H →L[ℂ] H) := by
  apply unitary_of_inner_surjective
  · intro x y
    simp only [spatialMap_apply]
    rw [← adjoint_inner_right, ← star_eq_adjoint, ← end_mul, ← automorphism_star σ (rank x e), ← map_mul,
      star_rank, rank_mul, map_smul, smul_apply, hp, inner_smul_right, hξ, mul_one]
  · intro y
    let A := σ.symm (rank y ξ)
    refine ⟨A e, ?_⟩
    have h := DFunLike.congr_fun (spatialMap_intertwines σ e ξ A) e
    simpa only [A, end_mul, spatialMap_apply, StarAlgEquiv.apply_symm_apply, hp,
      rank_apply, hξ, one_smul] using h

theorem central_scalar (e : H) (he : inner ℂ e e = 1) (B : H →L[ℂ] H)
    (hB : ∀ A, B * A = A * B) : B = inner ℂ e (B e) • (1 : H →L[ℂ] H) := by
  ext x
  have h := DFunLike.congr_fun (hB (rank x e)) e
  simpa only [end_mul, rank_apply, he, one_smul, smul_apply, end_one] using h

theorem differ_by_phase (e : H) (he : inner ℂ e e = 1) (A B : H →L[ℂ] H)
    (hB : B ∈ unitary (H →L[ℂ] H))
    (σ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hA' : ∀ T, A * T = σ T * A) (hB' : ∀ T, B * T = σ T * B) :
    A = inner ℂ (B e) (A e) • B := by
  have hm : ∀ T, star B * σ T = T * star B := by
    intro T
    calc
      star B * σ T = star B * (σ T * B) * star B := by
        rw [mul_assoc (star B), mul_assoc (σ T), Unitary.mul_star_self_of_mem hB, mul_one]
      _ = T * star B := by
        rw [← hB', ← mul_assoc (star B), Unitary.star_mul_self_of_mem hB, one_mul]
  have hc := central_scalar e he (star B * A) (fun T => by
    rw [mul_assoc, hA', ← mul_assoc, hm, mul_assoc])
  have h := congrArg (fun V : H →L[ℂ] H => B * V) hc
  change B * (star B * A) = B * (inner ℂ e ((star B * A) e) • 1) at h
  rw [← mul_assoc, Unitary.mul_star_self_of_mem hB, one_mul, mul_smul_comm,
    mul_one, end_mul, star_eq_adjoint, adjoint_inner_right] at h
  exact h

end Operators
end OMA.MO466328

namespace OMA.MO466328

section LocalSpatial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weak_to_strong {X : Type*} [TopologicalSpace X] {f : X → H} {x : X}
    (hw : ContinuousAt (fun t => inner ℂ (f t) (f x)) x)
    (hn : ∀ᶠ t in 𝓝 x, ‖f t‖ = ‖f x‖) : ContinuousAt f x := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let g (t : X) := ‖f x‖ ^ 2 - 2 * (inner ℂ (f t) (f x)).re + ‖f x‖ ^ 2
  have hg : ContinuousAt g x :=
    (continuousAt_const.sub (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hw))).add
      continuousAt_const
  have hgx : g x = 0 := by
    dsimp [g]
    change ‖f x‖ ^ 2 - 2 * RCLike.re (inner ℂ (f x) (f x)) + ‖f x‖ ^ 2 = 0
    rw [inner_self_eq_norm_mul_norm]
    ring
  have h : Tendsto g (𝓝 x) (𝓝 0) := hgx ▸ hg.tendsto
  have hh : Tendsto (fun t => Real.sqrt (g t)) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using! Real.continuous_sqrt.continuousAt.tendsto.comp h
  apply hh.congr'
  filter_upwards [hn] with t ht
  have hg' : ‖f t - f x‖ ^ 2 = g t := by
    rw [norm_sub_sq (𝕜 := ℂ), ht]
    rfl
  rw [← hg', Real.sqrt_sq (norm_nonneg _)]

theorem unitary_apply_continuousAt {X : Type*} [TopologicalSpace X]
    {V : X → H →L[ℂ] H} {x : X} {g : X → H}
    (hg : ContinuousAt g x) (hV : ContinuousAt (fun t => V t (g x)) x)
    (hu : ∀ᶠ t in 𝓝 x, V t ∈ unitary (H →L[ℂ] H)) :
    ContinuousAt (fun t => V t (g t)) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu, Metric.tendsto_nhds.mp hg.tendsto (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hV.tendsto (ε / 2) (by positivity)] with t ht hgt hVt
  calc
    dist (V t (g t)) (V x (g x)) ≤
        dist (V t (g t)) (V t (g x)) + dist (V t (g x)) (V x (g x)) :=
      dist_triangle _ _ _
    _ = dist (g t) (g x) + dist (V t (g x)) (V x (g x)) := by
      rw [dist_eq_norm (V t (g t)), ← map_sub, norm_apply_unitary ht, ← dist_eq_norm]
    _ < ε := by linarith

theorem local_spatial
    (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hzero : ∀ A, σ 0 A = A)
    (hw : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t => inner ℂ (σ t A ξ) η)
    (e : H) (he : inner ℂ e e = 1) :
    ∃ (r : ℝ) (V : ℝ → H →L[ℂ] H), 0 < r ∧ V 0 = 1 ∧
      (∀ t, |t| < r → V t ∈ unitary (H →L[ℂ] H)) ∧
      (∀ t A, V t * A = σ t A * V t) ∧
      ∀ (t : ℝ) (x : H), |t| < r → ContinuousAt (fun s => V s x) t := by
  -- Normalize the image of the reference vector under the moved projection.
  let P : H →L[ℂ] H := rank e e
  let ν (t : ℝ) := ‖σ t P e‖
  have hp : P * P = P := by simp only [P, rank_mul, he, one_smul]
  have hpA (t : ℝ) : σ t P * σ t P = σ t P := by rw [← map_mul, hp]
  have hsA (t : ℝ) : star (σ t P) = σ t P := by rw [← automorphism_star (σ t) P, show star P = P from star_rank e e]
  have hνeq (t : ℝ) : ν t = Real.sqrt (inner ℂ (σ t P e) e).re := by
    rw [inner_projection_eq_norm_sq _ _ (hpA t) (hsA t), ← Complex.ofReal_pow, Complex.ofReal_re,
      Real.sqrt_sq (norm_nonneg _)]
  have hν : Continuous ν := by
    have hνfun : ν = fun t => Real.sqrt (inner ℂ (σ t P e) e).re := funext hνeq
    rw [hνfun]
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp (hw P e e))
  have hν0 : ν 0 = 1 := by
    have hPe : P e = e := by simp only [P, rank_apply, he, one_smul]
    rw [hνeq, hzero, hPe, he, Complex.one_re, Real.sqrt_one]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ν t :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hν.continuousAt (by rw [hν0]; norm_num)
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  have hpos (t : ℝ) (ht : |t| < r) : 0 < ν t := hsmall (by simpa [Real.dist_eq] using ht)
  let q (t : ℝ) : ℂ := (ν t : ℂ)⁻¹
  let V (t : ℝ) : H →L[ℂ] H := q t • spatialMap (σ t) e e
  have hVapp (t : ℝ) (x : H) : V t x = q t • σ t (rank x e) e := by
    simp only [V, smul_apply, spatialMap_apply]
  have hV0 : V 0 = 1 := by
    ext x
    simp only [hVapp, q, hν0, hzero, Complex.ofReal_one, inv_one, rank_apply, he, one_smul, end_one]
  have hUnit (t : ℝ) (ht : |t| < r) : V t ∈ unitary (H →L[ℂ] H) := by
    let ξ : H := q t • σ t P e
    have hξnorm : ‖ξ‖ = 1 := by
      change ‖q t • σ t P e‖ = 1
      rw [norm_smul, show ‖σ t P e‖ = ν t from rfl]
      simp only [q, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos t ht)]
      exact inv_mul_cancel₀ (hpos t ht).ne'
    have hξ : inner ℂ ξ ξ = 1 := by
      calc
        _ = (‖ξ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
        _ = _ := by simp [hξnorm]
    have hpξ : σ t P ξ = ξ := by
      change σ t P (q t • σ t P e) = _
      rw [map_smul, ← end_mul, hpA]
    have hEq : V t = spatialMap (σ t) e ξ := by
      ext x
      rw [hVapp, spatialMap_apply]
      change q t • σ t (rank x e) e = σ t (rank x e) (q t • σ t P e)
      rw [map_smul, ← end_mul, ← map_mul, show rank x e * P = rank x e by
        simp only [P, rank_mul, he, one_smul]]
    rw [hEq]
    exact spatialMap_unitary (σ t) e ξ hξ hpξ
  refine ⟨r, V, hr, hV0, hUnit, ?_, ?_⟩
  · intro t A
    dsimp [V]
    rw [smul_mul_assoc, mul_smul_comm, spatialMap_intertwines]
  · intro t x ht
    apply weak_to_strong
    · have hqc : ContinuousAt q t :=
        (Complex.continuous_ofReal.comp hν).continuousAt.inv₀
          (by change (ν t : ℂ) ≠ 0; exact_mod_cast (hpos t ht).ne')
      simp only [hVapp, inner_smul_left]
      exact (continuous_star.continuousAt.comp hqc).mul (hw (rank x e) e (V t x)).continuousAt
    · filter_upwards [(continuous_abs.continuousAt (x := t)).eventually_lt
        (continuousAt_const (y := r)) ht] with s hs
      rw [norm_apply_unitary (hUnit s hs), norm_apply_unitary (hUnit t ht)]

end LocalSpatial
end OMA.MO466328

open Filter Set intervalIntegral
open scoped Topology Interval

namespace OMA.MO466328

theorem local_cocycle_trivial (c : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry c))
    (a : ℝ) (ha : 0 < a)
    (hz : ∀ x, c x 0 = 0)
    (hC : ∀ x y z, |x| < 2 * a → |y| < 2 * a → |z| < 2 * a →
      c x y + c (x + y) z = c x (y + z) + c y z) :
    ∃ b : ℝ → ℝ, Continuous b ∧ b 0 = 0 ∧
      ∀ x y, |x| < a → |y| < a → c x y = b (x + y) - b x - b y := by
  -- Averaging replaces the cocycle by one differentiable in its second variable.
  let F (x : ℝ) := (∫ z in 0..a, c x z) / a
  let D (x y : ℝ) := c x y + F (x + y) - F x - F y
  let J (x y : ℝ) := ((∫ z in y..(y + a), c x z) - ∫ z in 0..a, c x z) / a
  let k (x y : ℝ) := (c x (y + a) - c x y) / a
  have hcx (x : ℝ) : Continuous (c x) := hc.comp (continuous_const.prodMk continuous_id)
  have hF : Continuous F :=
    (continuous_parametric_intervalIntegral_of_continuous' hc 0 a).div_const a
  have hJ (x y : ℝ) (hx : |x| < 2 * a) (hy : |y| < 2 * a) : D x y = J x y := by
    have h := integral_congr (μ := MeasureTheory.volume) (a := 0) (b := a)
      (f := fun z => c x y + c (x + y) z) (g := fun z => c x (z + y) + c y z)
      (fun z hz' => by
        rw [uIcc_of_le ha.le] at hz'
        dsimp only
        rw [add_comm z y]
        exact hC x y z hx hy (by rw [abs_of_nonneg hz'.1]; linarith [hz'.2]))
    have hshift : Continuous (fun z : ℝ => c x (z + y)) :=
      (hcx x).comp (continuous_id.add continuous_const)
    rw [integral_add ((continuous_const : Continuous (fun _ : ℝ => c x y)).intervalIntegrable 0 a)
        ((hcx (x + y)).intervalIntegrable 0 a),
      integral_add (hshift.intervalIntegrable 0 a)
        ((hcx y).intervalIntegrable 0 a), integral_const, integral_comp_add_right] at h
    simp only [zero_add, sub_zero, smul_eq_mul, add_comm a y] at h
    dsimp [D, F, J]
    apply (eq_div_iff (ne_of_gt ha)).2
    field_simp
    linarith
  have hJderiv (x y : ℝ) : HasDerivAt (J x) (k x y) y := by
    let L (z : ℝ) := ∫ t in 0..z, c x t
    have hL (z : ℝ) : HasDerivAt L (c x z) z :=
      integral_hasDerivAt_right ((hcx x).intervalIntegrable _ _)
        (hcx x).stronglyMeasurable.stronglyMeasurableAtFilter (hcx x).continuousAt
    have hLadd : HasDerivAt (fun z => L (z + a)) (c x (y + a)) y := by
      simpa only [Function.comp_def, id_eq, mul_one] using! (hL (y + a)).comp y ((hasDerivAt_id y).add_const a)
    apply (((hLadd.sub (hL y)).sub_const _).div_const a).congr_of_eventuallyEq
    filter_upwards with z
    have hz' := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hcx x).intervalIntegrable 0 z) ((hcx x).intervalIntegrable z (z + a))
    dsimp [J, L]
    congr 2
    linarith
  have hDer (x y : ℝ) (hx : |x| < 2 * a) (hy : |y| < 2 * a) :
      HasDerivAt (D x) (k x y) y := by
    apply (hJderiv x y).congr_of_eventuallyEq
    filter_upwards [(continuous_abs.continuousAt (x := y)).eventually_lt
      (continuousAt_const (y := 2 * a)) hy] with z hz'
    exact hJ x z hx hz'
  have hDC (x y z : ℝ) (hx : |x| < 2 * a) (hy : |y| < 2 * a) (hz' : |z| < 2 * a) :
      D x y + D (x + y) z = D x (y + z) + D y z := by
    dsimp [D]
    rw [add_assoc x y z]
    linarith [hC x y z hx hy hz']
  have hk (x y : ℝ) (hx : |x| < a) (hy : |y| < a) :
      k x y = k (x + y) 0 - k y 0 := by
    have hx' : |x| < 2 * a := by linarith
    have hy' : |y| < 2 * a := by linarith
    have h0 : |(0 : ℝ)| < 2 * a := by simp; linarith
    have hxy : |x + y| < 2 * a := (abs_add_le x y).trans_lt (by linarith)
    have hd₁ := (hDer (x + y) 0 hxy h0).const_add (D x y)
    have hd₂ : HasDerivAt (fun z => D x (y + z)) (k x y) 0 := by
      simpa only [Function.comp_def, id_eq, add_zero, mul_one] using!
        (hDer x (y + 0) hx' (by simpa using hy')).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add y)
    have hd₃ := hd₂.add (hDer y 0 hy' h0)
    have heq : (fun z => D x y + D (x + y) z) =ᶠ[𝓝 0]
        (fun z => D x (y + z) + D y z) := by
      filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt
        (continuousAt_const (y := 2 * a)) h0] with z hz'
      exact hDC x y z hx' hy' hz'
    linarith [hd₁.unique (hd₃.congr_of_eventuallyEq heq)]
  have hkc : Continuous (fun x => k x 0) := by
    apply Continuous.div_const _ a
    exact (hc.comp (continuous_id.prodMk continuous_const)).sub
      (hc.comp (continuous_id.prodMk continuous_const))
  let G (x : ℝ) := ∫ t in 0..x, k t 0
  have hGder (x : ℝ) : HasDerivAt G (k x 0) x :=
    integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
      hkc.stronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
  have hG0 : G 0 = 0 := integral_same
  have hF0 : F 0 = 0 := by
    have hc0 (z : ℝ) (hz' : z ∈ uIcc 0 a) : c 0 z = 0 := by
      rw [uIcc_of_le ha.le] at hz'
      have h0 : |(0 : ℝ)| < 2 * a := by simp; linarith
      have hh := hC 0 0 z h0 h0 (by rw [abs_of_nonneg hz'.1]; linarith [hz'.2])
      rw [zero_add, zero_add, hz 0, zero_add] at hh
      linarith
    have hzF : (∫ z in 0..a, c 0 z) = ∫ _ : ℝ in 0..a, (0 : ℝ) := integral_congr hc0
    simp [F, hzF]
  refine ⟨fun x => G x - F x, (continuous_iff_continuousAt.2
    (fun x => (hGder x).continuousAt)).sub hF, by simp [hG0, hF0], ?_⟩
  intro x y hx hy
  let Q (z : ℝ) := D x z - (G (x + z) - G x - G z)
  have hQ (z : ℝ) (hz' : |z| < a) : HasDerivAt Q 0 z := by
    have hGadd : HasDerivAt (fun t => G (x + t)) (k (x + z) 0) z := by
      simpa only [Function.comp_def, id_eq, mul_one] using! (hGder (x + z)).comp z ((hasDerivAt_id z).const_add x)
    have hqd := (hDer x z (by linarith) (by linarith)).sub
      ((hGadd.sub_const (G x)).sub (hGder z))
    rw [hk x z hx hz', sub_self] at hqd
    exact hqd
  have hQeq : Q y = Q 0 := by
    have hOpen : IsOpen (Ioo (-a) a) := isOpen_Ioo
    have hzero (z : ℝ) (hz' : z ∈ Ioo (-a) a) : HasDerivAt Q 0 z :=
      hQ z (abs_lt.mpr hz')
    apply (convex_Ioo (-a) a).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    · exact fun z hz' => (hzero z hz').differentiableAt.differentiableWithinAt
    · intro z hz'
      rw [(hzero z hz').hasFDerivAt.hasFDerivWithinAt.fderivWithin (hOpen.uniqueDiffOn z hz')]
      simp
    · exact abs_lt.mp hy
    · exact ⟨by linarith, ha⟩
  dsimp [Q, D] at hQeq
  rw [hz, add_zero, hF0, hG0] at hQeq
  linarith

end OMA.MO466328

namespace OMA.MO466328

noncomputable def phaseExp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem phaseExp_add (x y : ℝ) : phaseExp (x + y) = phaseExp x * phaseExp y := by
  simp only [phaseExp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phaseExp_zero : phaseExp 0 = 1 := by simp [phaseExp]

theorem phaseExp_continuous : Continuous phaseExp :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem phaseExp_arg (z : ℂ) (hz : ‖z‖ = 1) : phaseExp z.arg = z := by
  have hne : z ≠ 0 := by
    intro h
    simp [h] at hz
  have heq : (z.arg : ℂ) * Complex.I = Complex.log z := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.log_re, hz]
    · simp [Complex.mul_im, Complex.log_im]
  rw [phaseExp, heq, Complex.exp_log hne]

theorem phaseExp_inj {x y : ℝ} (hx : |x| < 2) (hy : |y| < 2)
    (h : phaseExp x = phaseExp y) : x = y := by
  have hi (v : ℝ) : ((v : ℂ) * Complex.I).im = v := by simp [Complex.mul_im]
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  have heq : (x : ℂ) * Complex.I = (y : ℂ) * Complex.I := by
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
    · rw [hi]; linarith [Real.pi_gt_three]
    · rw [hi]; linarith [Real.pi_gt_three]
    · rw [hi]; linarith [Real.pi_gt_three]
    · rw [hi]; linarith [Real.pi_gt_three]
    · exact h
  simpa only [hi] using congrArg Complex.im heq

section CorrectPhase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem phaseExp_smul_unitary (t : ℝ) {V : H →L[ℂ] H}
    (hV : V ∈ unitary (H →L[ℂ] H)) : phaseExp t • V ∈ unitary (H →L[ℂ] H) := by
  have hnorm : ‖phaseExp t‖ = 1 := by simp [phaseExp, Complex.norm_exp, Complex.mul_re]
  have hscalar : star (phaseExp t) * phaseExp t = 1 := by
    change (starRingEnd ℂ) (phaseExp t) * phaseExp t = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  apply Unitary.mem_iff.mpr
  constructor
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, Unitary.star_mul_self_of_mem hV,
      smul_smul, hscalar, one_smul]
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, Unitary.mul_star_self_of_mem hV,
      smul_smul, mul_comm (phaseExp t), hscalar, one_smul]

theorem correct_phase
    (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : ∀ s t A, σ (s + t) A = σ s (σ t A))
    (e : H) (he : inner ℂ e e = 1) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (V : ℝ → H →L[ℂ] H) (hV0 : V 0 = 1)
    (hVu : ∀ t, |t| < r₀ → V t ∈ unitary (H →L[ℂ] H))
    (hVi : ∀ t A, V t * A = σ t A * V t)
    (hVc : ∀ (t : ℝ) (x : H), |t| < r₀ → ContinuousAt (fun s => V s x) t) :
    ∃ (r : ℝ) (W : ℝ → H →L[ℂ] H), 0 < r ∧ W 0 = 1 ∧
      (∀ t, |t| < r → W t ∈ unitary (H →L[ℂ] H)) ∧
      (∀ t A, W t * A = σ t A * W t) ∧
      (∀ x : H, ContinuousAt (fun s => W s x) 0) ∧
      ∀ s t, |s| < r → |t| < r → |s + t| < r → W (s + t) = W s * W t := by
  let p (s t : ℝ) := inner ℂ (V (s + t) e) (V s (V t e))
  have hp0 (s : ℝ) (hs : |s| < r₀) : p s 0 = 1 := by
    simp only [p, add_zero, hV0, end_one, preserve_inner_of_unitary (hVu s hs), he]
  have hpmul (s t : ℝ) (hst : |s + t| < r₀) :
      V s * V t = p s t • V (s + t) := by
    apply differ_by_phase e he _ _ (hVu _ hst) (σ (s + t))
    · intro A
      rw [mul_assoc, hVi t A, ← mul_assoc, hVi s (σ t A), ← hσ s t A, mul_assoc]
    · exact hVi (s + t)
  have hen : ‖e‖ ≠ 0 := by
    intro hn
    have hz : e = 0 := norm_eq_zero.mp hn
    simp [hz] at he
  have hpNorm (s t : ℝ) (hs : |s| < r₀) (ht : |t| < r₀) (hst : |s + t| < r₀) :
      ‖p s t‖ = 1 := by
    have hh := congrArg (fun A : H →L[ℂ] H => ‖A e‖) (hpmul s t hst)
    have hn : ‖e‖ = ‖p s t‖ * ‖e‖ := by
      simpa only [end_mul, smul_apply, norm_smul, norm_apply_unitary (hVu s hs),
        norm_apply_unitary (hVu t ht), norm_apply_unitary (hVu _ hst)] using hh
    exact mul_right_cancel₀ hen (by simpa only [one_mul] using hn.symm)
  have hpC (x y z : ℝ) (hxy : |x + y| < r₀) (hyz : |y + z| < r₀)
      (hxyz : |x + y + z| < r₀) :
      p x y * p (x + y) z = p x (y + z) * p y z := by
    have hxyz' : |x + (y + z)| < r₀ := by rwa [← add_assoc]
    have hh : (p x y * p (x + y) z) • V (x + y + z) =
        (p x (y + z) * p y z) • V (x + y + z) := calc
      _ = (V x * V y) * V z := by
        rw [hpmul x y hxy, smul_mul_assoc, hpmul (x + y) z hxyz, smul_smul]
      _ = V x * (V y * V z) := mul_assoc _ _ _
      _ = _ := by
        rw [hpmul y z hyz, mul_smul_comm, hpmul x (y + z) hxyz', smul_smul,
          add_assoc x y z, mul_comm (p y z)]
    have h := congrArg (fun A : H →L[ℂ] H => inner ℂ (V (x + y + z) e) (A e)) hh
    simpa only [smul_apply, inner_smul_right, preserve_inner_of_unitary (hVu _ hxyz), he,
      mul_one] using h
  have hpcont (s t : ℝ) (hs : |s| < r₀) (ht : |t| < r₀) (hst : |s + t| < r₀) :
      ContinuousAt (Function.uncurry p) (s, t) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => V (q.1 + q.2) e) (s, t) :=
      (hVc _ e hst).comp (f := fun q : ℝ × ℝ => q.1 + q.2) (x := (s, t))
        (continuous_fst.add continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ => V q.1 (V q.2 e)) (s, t) := by
      have hg : ContinuousAt (fun q : ℝ × ℝ => V q.2 e) (s, t) :=
        (hVc t e ht).comp (f := Prod.snd) (x := (s, t)) continuous_snd.continuousAt
      have hVg : ContinuousAt (fun q : ℝ × ℝ => V q.1 (V t e)) (s, t) :=
        (hVc s (V t e) hs).comp (f := Prod.fst) (x := (s, t)) continuous_fst.continuousAt
      apply unitary_apply_continuousAt (V := fun q : ℝ × ℝ => V q.1) hg hVg
      have h : ContinuousAt (fun q : ℝ × ℝ => |q.1|) (s, t) :=
        (continuous_abs.comp continuous_fst).continuousAt
      filter_upwards [h.eventually_lt (continuousAt_const (y := r₀)) hs] with q hq
      exact hVu q.1 hq
    exact h1.inner h2
  have hzero : |(0 : ℝ)| < r₀ := by simpa using hr₀
  have hp00 : p 0 0 = 1 := hp0 0 hzero
  have hpc := hpcont 0 0 hzero hzero (by simpa using hzero)
  have hpre : ContinuousAt (fun q : ℝ × ℝ => (p q.1 q.2).re) (0, 0) :=
    Complex.continuous_re.continuousAt.comp hpc
  have hparg : ContinuousAt (fun q : ℝ × ℝ => (p q.1 q.2).arg) (0, 0) :=
    (Complex.continuousAt_arg (by
      change p 0 0 ∈ Complex.slitPlane
      rw [hp00, Complex.mem_slitPlane_iff]
      exact Or.inl (by norm_num))).comp hpc
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      0 < (p q.1 q.2).re ∧ |(p q.1 q.2).arg| < 1 :=
    ((continuousAt_const (y := (0 : ℝ))).eventually_lt hpre (by
      change 0 < (p 0 0).re
      rw [hp00]; norm_num)).and
      ((continuous_abs.continuousAt.comp hparg).eventually_lt
        (continuousAt_const (y := (1 : ℝ))) (by
          change |(p 0 0).arg| < 1
          rw [hp00, Complex.arg_one]; norm_num))
  obtain ⟨r₁, hr₁, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsmall' (x y : ℝ) (hx : |x| < r₁) (hy : |y| < r₁) :
      0 < (p x y).re ∧ |(p x y).arg| < 1 := hsmall (y := (x, y)) (by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using And.intro hx hy)
  let a := min r₀ r₁ / 10
  have ha : 0 < a := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have ha₀ : 10 * a ≤ r₀ := by dsimp [a]; linarith [min_le_left r₀ r₁]
  have ha₁ : 10 * a ≤ r₁ := by dsimp [a]; linarith [min_le_right r₀ r₁]
  -- Keep the arguments in the neighborhood where the phase has a continuous argument.
  let d := 4 * a
  let clip (x : ℝ) := max (-d) (min d x)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclip_bound (x : ℝ) : |clip x| ≤ d := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by dsimp [d]; linarith) (min_le_left _ _)⟩
  have hclip_eq (x : ℝ) (hx : |x| ≤ d) : clip x = x := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    simp only [clip, min_eq_right hhi, max_eq_right hlo]
  have hclip0 : clip 0 = 0 := hclip_eq 0 (by simp [d, ha.le])
  let c (x y : ℝ) := (p (clip x) (clip y)).arg
  have hcsmall (x y : ℝ) : |c x y| < 1 :=
    (hsmall' _ _ (by linarith [hclip_bound x, show d = 4 * a from rfl])
      (by linarith [hclip_bound y, show d = 4 * a from rfl])).2
  have hc : Continuous (Function.uncurry c) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, y⟩
    have hx := hclip_bound x
    have hy := hclip_bound y
    have hq := hpcont (clip x) (clip y)
      (by dsimp [d] at hx; linarith) (by dsimp [d] at hy; linarith)
      (by dsimp [d] at hx hy; linarith [abs_add_le (clip x) (clip y)])
    have hs : p (clip x) (clip y) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl
        (hsmall' _ _ (by dsimp [d] at hx; linarith) (by dsimp [d] at hy; linarith)).1)
    have hcl : ContinuousAt (fun q : ℝ × ℝ => (clip q.1, clip q.2)) (x, y) :=
      ((hclip.comp continuous_fst).prodMk (hclip.comp continuous_snd)).continuousAt
    have hcp : ContinuousAt (fun q : ℝ × ℝ => p (clip q.1) (clip q.2)) (x, y) :=
      hq.comp (f := fun q : ℝ × ℝ => (clip q.1, clip q.2)) (x := (x, y)) hcl
    exact (Complex.continuousAt_arg hs).comp
      (f := fun q : ℝ × ℝ => p (clip q.1) (clip q.2)) (x := (x, y)) hcp
  have hc0 (x : ℝ) : c x 0 = 0 := by
    have hx := hclip_bound x
    dsimp [d] at hx
    simp only [c, hclip0, hp0 _ (by linarith), Complex.arg_one]
  have hcexp (x y : ℝ) (hx : |x| ≤ d) (hy : |y| ≤ d) :
      phaseExp (c x y) = p x y := by
    dsimp [c]
    rw [hclip_eq x hx, hclip_eq y hy]
    dsimp [d] at hx hy
    exact phaseExp_arg _ (hpNorm x y (by linarith) (by linarith)
      (by linarith [abs_add_le x y]))
  have hcC (x y z : ℝ) (hx : |x| < 2 * a) (hy : |y| < 2 * a) (hz : |z| < 2 * a) :
      c x y + c (x + y) z = c x (y + z) + c y z := by
    have hxy : |x + y| ≤ 4 * a := (abs_add_le x y).trans (by linarith)
    have hyz : |y + z| ≤ 4 * a := (abs_add_le y z).trans (by linarith)
    have hX : |x| ≤ d := by dsimp [d]; linarith
    have hY : |y| ≤ d := by dsimp [d]; linarith
    have hZ : |z| ≤ d := by dsimp [d]; linarith
    apply phaseExp_inj
    · exact (abs_add_le _ _).trans_lt (by linarith [hcsmall x y, hcsmall (x + y) z])
    · exact (abs_add_le _ _).trans_lt (by linarith [hcsmall x (y + z), hcsmall y z])
    · rw [phaseExp_add, phaseExp_add, hcexp x y hX hY, hcexp (x + y) z hxy hZ,
        hcexp x (y + z) hX hyz, hcexp y z hY hZ]
      exact hpC x y z (by linarith) (by linarith) (by linarith [abs_add_le (x + y) z])
  obtain ⟨b, hb, hb0, hbeq⟩ := local_cocycle_trivial c hc a ha hc0 hcC
  let W (t : ℝ) : H →L[ℂ] H := phaseExp (b t) • V t
  refine ⟨a, W, ha, by simp only [W, hb0, phaseExp_zero, one_smul, hV0], ?_, ?_, ?_, ?_⟩
  · exact fun t ht => phaseExp_smul_unitary _ (hVu t (by linarith))
  · intro t A
    dsimp [W]
    rw [smul_mul_assoc, mul_smul_comm, hVi]
  · intro x
    have hphase : ContinuousAt (fun s : ℝ => phaseExp (b s)) 0 :=
      (phaseExp_continuous.comp hb).continuousAt
    simpa only [W, smul_apply, Pi.smul_apply] using! hphase.smul (hVc 0 x hzero)
  · intro s t hs ht hst
    have hs' : |s| ≤ d := by dsimp [d]; linarith
    have ht' : |t| ≤ d := by dsimp [d]; linarith
    have hst' : |s + t| < r₀ := by linarith
    dsimp [W]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hpmul s t hst', smul_smul,
      ← hcexp s t hs' ht', ← phaseExp_add, ← phaseExp_add]
    have hh : b s + b t + c s t = b (s + t) := by linarith [hbeq s t hs ht]
    rw [hh]

end CorrectPhase
end OMA.MO466328

namespace OMA.MO466328

theorem extend_local {M : Type*} [Monoid M] (V : ℝ → M) (r : ℝ) (hr : 0 < r)
    (h0 : V 0 = 1) (hadd : ∀ s t, |s| < r → |t| < r → |s + t| < r →
      V (s + t) = V s * V t) :
    ∃ U : ℝ → M, (∀ s t, U (s + t) = U s * U t) ∧
      ∀ (t : ℝ) (n : ℕ), 0 < n → |t / (n : ℝ)| < r →
        U t = V (t / (n : ℝ)) ^ n := by
  have hsteps (x : ℝ) (n : ℕ) (hn : |(n : ℝ) * x| < r) :
      V ((n : ℝ) * x) = V x ^ n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hn' : ((n : ℝ) + 1) * |x| < r := by
        rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)), Nat.cast_succ] at hn
      have hn₁ : |(n : ℝ) * x| < r := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        linarith [abs_nonneg x]
      have hx : |x| < r :=
        lt_of_le_of_lt (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg x)]) hn'
      rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
      rw [hadd _ _ hn₁ hx hn, ih hn₁, pow_succ]
  have hden (b : ℝ) (hb : 0 ≤ b) :
      ∃ n : ℕ, 0 < n ∧ b / (n : ℝ) < r := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / r)
    have hnp : 0 < (n : ℝ) := (div_nonneg hb hr.le).trans_lt hn
    exact ⟨n, by exact_mod_cast hnp, (div_lt_iff₀ hnp).2 (by
      rw [mul_comm]; exact (div_lt_iff₀ hr).1 hn)⟩
  have hex (t : ℝ) : ∃ n : ℕ, 0 < n ∧ |t / (n : ℝ)| < r := by
    obtain ⟨n, hn, h⟩ := hden |t| (abs_nonneg t)
    exact ⟨n, hn, by simpa only [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h⟩
  choose N hN hNsmall using hex
  -- A common refinement makes the result independent of the subdivision.
  have hcompare (t : ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (hsm : |t / (m : ℝ)| < r) (hsn : |t / (n : ℝ)| < r) :
      V (t / (m : ℝ)) ^ m = V (t / (n : ℝ)) ^ n := by
    let y : ℝ := t / ((m : ℝ) * (n : ℝ))
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmy : (m : ℝ) * y = t / (n : ℝ) := by dsimp [y]; field_simp
    have hny : (n : ℝ) * y = t / (m : ℝ) := by dsimp [y]; field_simp
    have hmV := hsteps y m (by rwa [hmy])
    have hnV := hsteps y n (by rwa [hny])
    rw [hmy] at hmV
    rw [hny] at hnV
    rw [hmV, hnV, ← pow_mul, ← pow_mul, mul_comm m n]
  let U (t : ℝ) := V (t / (N t : ℝ)) ^ N t
  have hU (t : ℝ) (n : ℕ) (hn : 0 < n) (hs : |t / (n : ℝ)| < r) :
      U t = V (t / (n : ℝ)) ^ n := hcompare t (N t) n (hN t) hn (hNsmall t) hs
  refine ⟨U, ?_, hU⟩
  intro x y
  obtain ⟨n, hn, hsmall⟩ := hden (|x| + |y|) (by positivity)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs (t : ℝ) (ht : |t| ≤ |x| + |y|) : |t / (n : ℝ)| < r := by
    rw [abs_div, abs_of_nonneg hn'.le]
    exact (div_le_div_of_nonneg_right ht hn'.le).trans_lt hsmall
  have hx := hs x (le_add_of_nonneg_right (abs_nonneg y))
  have hy := hs y (le_add_of_nonneg_left (abs_nonneg x))
  have hxy := hs (x + y) (abs_add_le x y)
  have hxy' : |x / (n : ℝ) + y / (n : ℝ)| < r := by rwa [← add_div]
  have hp := hadd _ _ hx hy hxy'
  have hcomm : Commute (V (x / (n : ℝ))) (V (y / (n : ℝ))) := by
    have hq := hadd (y / (n : ℝ)) (x / (n : ℝ)) hy hx (by rwa [add_comm])
    rw [add_comm] at hq
    exact hp.symm.trans hq
  rw [hU _ n hn hxy, hU _ n hn hx, hU _ n hn hy, add_div, hp, hcomm.mul_pow]

end OMA.MO466328

open OMA.MO466328 in
theorem OMA.solution : type_of% @OMA.S_mo_466328.main := by
  intro H _ _ _ σ hσ hw
  classical
  have hzero (A : H →L[ℂ] H) : σ 0 A = A := by
    apply (σ 0).injective
    exact (by simpa only [zero_add] using hσ 0 0 A : σ 0 A = σ 0 (σ 0 A)).symm
  cases subsingleton_or_nontrivial H with
  | inl h =>
    let := h
    exact ⟨fun _ => 1, fun _ => (unitary _).one_mem, by simp,
      fun _ => continuous_const, fun _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    let := h
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let e : H := ((‖v‖ : ℂ)⁻¹) • v
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hne : ‖e‖ = 1 := by
      simp only [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnv]
      exact inv_mul_cancel₀ hnv.ne'
    have he : inner ℂ e e = 1 := by
      calc
        _ = (‖e‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
        _ = _ := by simp [hne]
    obtain ⟨r₀, V, hr₀, hV0, hVu, hVi, hVc⟩ := local_spatial σ hzero hw e he
    obtain ⟨r, W, hr, hW0, hWu, hWi, hWc, hWadd⟩ :=
      correct_phase σ hσ e he r₀ hr₀ V hV0 hVu hVi hVc
    obtain ⟨U, hUadd, hU⟩ := extend_local W r hr hW0 hWadd
    have hnear (t : ℝ) (ht : |t| < r) : U t = W t := by
      simpa only [Nat.cast_one, div_one, pow_one] using
        hU t 1 Nat.one_pos (by simpa only [Nat.cast_one, div_one] using ht)
    have hUc0 (x : H) : ContinuousAt (fun t => U t x) 0 := by
      apply (hWc x).congr_of_eventuallyEq
      filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt
        (continuousAt_const (y := r)) (by simpa using hr)] with t ht
      rw [hnear t ht]
    have hUc (x : H) : Continuous fun t => U t x := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have ht : ContinuousAt (fun s : ℝ => s - t) t := continuousAt_id.sub continuousAt_const
      have hc : ContinuousAt (fun u => U u x) (t - t) := by simpa only [sub_self] using hUc0 x
      have hcomp : ContinuousAt (fun s : ℝ => U t (U (s - t) x)) t :=
        (U t).continuous.continuousAt.comp
          (hc.comp (f := fun s : ℝ => s - t) (x := t) ht)
      have heq : (fun s => U t (U (s - t) x)) = fun s => U s x := by
        funext s
        rw [← end_mul, ← hUadd, show t + (s - t) = s by ring]
      exact heq ▸ hcomp
    have hpow (t : ℝ) (n : ℕ) (A : H →L[ℂ] H) :
        W t ^ n * A = σ ((n : ℝ) * t) A * W t ^ n := by
      induction n generalizing A with
      | zero => simp [hzero]
      | succ n ih =>
        rw [pow_succ, mul_assoc, hWi, ← mul_assoc, ih, ← hσ, mul_assoc,
          Nat.cast_succ, add_mul, one_mul]
    have hu' (t : ℝ) : ∃ (n : ℕ), 0 < n ∧ |t / (n : ℝ)| < r := by
      obtain ⟨n, hn⟩ := exists_nat_gt (|t| / r)
      have hp : 0 < (n : ℝ) := (div_nonneg (abs_nonneg _) hr.le).trans_lt hn
      refine ⟨n, by exact_mod_cast hp, ?_⟩
      rw [abs_div, abs_of_pos hp]
      exact (div_lt_iff₀ hp).2 (by rw [mul_comm]; exact (div_lt_iff₀ hr).1 hn)
    refine ⟨U, ?_, hUadd, hUc, ?_⟩
    · intro t
      obtain ⟨n, hn, hs⟩ := hu' t
      rw [hU t n hn hs]
      exact (unitary _).pow_mem (hWu _ hs) n
    · intro t A
      obtain ⟨n, hn, hs⟩ := hu' t
      rw [hU t n hn hs, hpow]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show (n : ℝ) * (t / (n : ℝ)) = t by field_simp,
        mul_assoc, Unitary.mul_star_self_of_mem ((unitary _).pow_mem (hWu _ hs) n), mul_one]
