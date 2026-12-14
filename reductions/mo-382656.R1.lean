import OMAStatements.S_mo_382656

/- Credit: @bigdegenenergy.
The null directions of the Riesz Hessian give an exact cancellation case.
For instance, a dilation plus a quarter-turn with coefficients a and b satisfying
b² = (s+1)a² has every velocity difference in that cone. Outside the cancellation
case the remaining analytic task is a uniform bound for the weak form on tests;
no operator on the completed space is assumed. -/

namespace OMA.R_mo_382656_R1

open OMA.S_mo_382656
open MeasureTheory Filter
open scoped ContDiff Distributions InnerProductSpace Topology

/-- Off-diagonal cancellation for fields with all chords in the Hessian's null cone. -/
def H1 : Prop :=
  ∀ (s : ℝ), 0 < s → s < 2 → ∀ (v : Plane → Plane),
    (∀ x y : Plane, x ≠ y →
      (s + 2) * ⟪x - y, v x - v y⟫_ℝ ^ 2 = ‖x - y‖ ^ 2 * ‖v x - v y‖ ^ 2) →
    ∀ x y, kernel s v x y = 0

/-- The complementary estimate, stated as a bounded sesquilinear pairing on tests. -/
def H2 : Prop :=
  ∀ (s : ℝ), 0 < s → s < 2 → ∀ (v : Plane → Plane),
    ContDiff ℝ ∞ v → (∃ L : NNReal, LipschitzWith L v) →
    (∃ x y : Plane, x ≠ y ∧
      (s + 2) * ⟪x - y, v x - v y⟫_ℝ ^ 2 ≠ ‖x - y‖ ^ 2 * ‖v x - v y‖ ^ 2) →
    ∃ (A : Test →ₛₗ[starRingEnd ℂ] (Test →ₗ[ℂ] ℂ)) (C : ℝ), 0 ≤ C ∧
      ∀ f g : Test,
        A g f = (∫ x, star (homogeneousDerivative (1 - s / 2) g x) *
          singularIntegral s v (homogeneousDerivative (1 - s / 2) f) x) ∧
        ‖A g f‖ ≤ C * ‖testToL2 g‖ * ‖testToL2 f‖

lemma hessian_null (s : ℝ) (z w : Plane) (hz : z ≠ 0)
    (h : (s + 2) * ⟪z, w⟫_ℝ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2) :
    iteratedFDeriv ℝ 2 (rieszPotential s) z ![w, w] = 0 := by
  let p : ℝ := -s / 2
  let q : Plane → ℝ := fun u => ‖u‖ ^ 2
  let c := rieszConstant s
  have hq : 0 < q z := pow_pos (norm_pos_iff.mpr hz) 2
  have heq : rieszPotential s = fun u => c * q u ^ p := by
    funext u
    unfold rieszPotential
    change c * ‖u‖ ^ (-s) = c * (‖u‖ ^ (2 : ℕ)) ^ p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u)]
    congr 2
    change -s = (2 : ℝ) * (-s / 2)
    ring
  have first (u : Plane) (hu : q u ≠ 0) :
      fderiv ℝ (rieszPotential s) u w = c * (p * q u ^ (p - 1)) * (2 * ⟪u, w⟫_ℝ) := by
    rw [heq, (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.rpow_const (p := p)
      (Or.inl hu)).const_mul c).fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hcd : ContDiffAt ℝ 2 (rieszPotential s) z := by
    rw [heq]
    exact contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne hq.ne')
  have hdf : DifferentiableAt ℝ (fderiv ℝ (rieszPotential s)) z := by
    exact (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heval : fderiv ℝ (fun u => fderiv ℝ (rieszPotential s) u w) z w =
      fderiv ℝ (fderiv ℝ (rieszPotential s)) z w w := by
    rw [fderiv_clm_apply hdf (differentiableAt_const w)]
    simp
  have he : (fun u => fderiv ℝ (rieszPotential s) u w) =ᶠ[𝓝 z]
      (fun u => c * (p * q u ^ (p - 1)) * (2 * ⟪u, w⟫_ℝ)) := by
    have hcq : Continuous q := continuous_norm.pow 2
    filter_upwards [hcq.continuousAt.eventually_ne hq.ne'] with u hu
    exact first u hu
  have hi : HasFDerivAt (fun u : Plane => ⟪u, w⟫_ℝ) (innerSL ℝ w) z := by
    rw [show (fun u : Plane => ⟪u, w⟫_ℝ) = ⇑(innerSL ℝ w) by
      funext u
      exact real_inner_comm w u]
    exact (innerSL ℝ w).hasFDerivAt
  have h2 := ((((hasStrictFDerivAt_norm_sq z).hasFDerivAt.rpow_const (p := p - 1)
    (Or.inl hq.ne')).const_mul p).const_mul c).mul (hi.const_mul 2)
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (rieszPotential s)) z w w = 0
  change HasFDerivAt (fun u => c * (p * q u ^ (p - 1)) * (2 * ⟪u, w⟫_ℝ)) _ z at h2
  rw [← heval, he.fderiv_eq, h2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, two_nsmul, ← two_mul]
  change c * (p * q z ^ (p - 1)) * (2 * ‖w‖ ^ 2) +
    (2 * ⟪z, w⟫_ℝ) * (c * (p * (((p - 1) * q z ^ (p - 1 - 1)) *
      (2 * ⟪z, w⟫_ℝ)))) = 0
  have hr : q z ^ (p - 1) = q z ^ (p - 1 - 1) * q z := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  rw [hr]
  have hh : 2 * (p - 1) * ⟪z, w⟫_ℝ ^ 2 + q z * ‖w‖ ^ 2 = 0 := by
    dsimp [p, q]
    linarith only [h]
  calc
    _ = (c * p * q z ^ (p - 1 - 1) * 2) *
        (2 * (p - 1) * ⟪z, w⟫_ℝ ^ 2 + q z * ‖w‖ ^ 2) := by ring
    _ = 0 := by rw [hh, mul_zero]

/-- The special case can be proved without any Fourier or singular integral estimates. -/
theorem null_cone_cancellation : H1 := by
  intro s _ _ v hv x y
  classical
  by_cases h : x = y
  · simp [kernel, h]
  · simpa only [kernel, if_neg h] using
      hessian_null s (x - y) (v x - v y) (sub_ne_zero.mpr h) (hv x y h)

private lemma testToL2_ae (f : Test) : (testToL2 f : Plane → ℂ) =ᵐ[volume] f :=
  MemLp.coeFn_toLp _

private lemma weak_inner (g : Test) (u : L2) :
    (∫ x, star (g x) * u x) = ⟪testToL2 g, u⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testToL2_ae g] with x hx
  rw [hx, RCLike.inner_apply']
  rfl

private lemma represent_pairing
    (A : Test →ₛₗ[starRingEnd ℂ] (Test →ₗ[ℂ] ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ f g : Test, ‖A g f‖ ≤ C * ‖testToL2 g‖ * ‖testToL2 f‖) :
    ∃ B : L2 →L[ℂ] L2, ∀ f g : Test, ⟪testToL2 g, B (testToL2 f)⟫_ℂ = A g f := by
  let e : Test →ₗ[ℂ] L2 :=
    { toFun := testToL2
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [testToL2_ae (f + g), testToL2_ae f, testToL2_ae g,
          Lp.coeFn_add (testToL2 f) (testToL2 g)] with x hfg hf hg ha
        change testToL2 (f + g) x = (testToL2 f + testToL2 g) x
        rw [hfg, ha, Pi.add_apply, hf, hg]
        rfl
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [testToL2_ae (a • f), testToL2_ae f,
          Lp.coeFn_smul a (testToL2 f)] with x haf hf hs
        change testToL2 (a • f) x = (a • testToL2 f) x
        rw [haf, hs, Pi.smul_apply, hf]
        rfl }
  have hd : DenseRange e := by
    apply (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Plane))
      (F := ℂ) (p := 2) (by norm_num)).mono
    rintro u ⟨g, hg, hgc, hgd⟩
    let f : Test := ⟨g, hgd, hgc, by simp⟩
    exact ⟨f, Lp.ext ((testToL2_ae f).trans hg.symm)⟩
  let F : Test → L2 →L[ℂ] ℂ := fun g => (A g).extendOfNorm e
  have hF (g f : Test) : F g (e f) = A g f :=
    LinearMap.extendOfNorm_eq hd ⟨C * ‖e g‖, fun f => hA f g⟩ f
  have huniq (U V : L2 →L[ℂ] ℂ) (h : ∀ f, U (e f) = V (e f)) : U = V := by
    ext x
    exact (closure_minimal (by rintro _ ⟨f, rfl⟩; exact h f)
      (isClosed_eq U.continuous V.continuous)) (hd x)
  let G : Test →ₛₗ[starRingEnd ℂ] (L2 →L[ℂ] ℂ) :=
    { toFun := F
      map_add' := by
        intro g g'
        apply huniq
        intro f
        simp [hF]
      map_smul' := by
        intro a g
        apply huniq
        intro f
        simp [hF] }
  have hG (g : Test) : ‖G g‖ ≤ C * ‖e g‖ :=
    LinearMap.opNorm_extendOfNorm_le hd (mul_nonneg hC (norm_nonneg _)) (fun f => hA f g)
  let D : L2 →L⋆[ℂ] (L2 →L[ℂ] ℂ) := G.extendOfNorm e
  let B := InnerProductSpace.continuousLinearMapOfBilin D
  refine ⟨B.adjoint, fun f g => ?_⟩
  change ⟪e g, B.adjoint (e f)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪InnerProductSpace.continuousLinearMapOfBilin D (e g), e f⟫_ℂ = _
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
  rw [show D (e g) = G g from LinearMap.extendOfNorm_eq hd ⟨C, hG⟩ g]
  exact hF g f

theorem main : H1 → H2 → type_of% @OMA.S_mo_382656.main := by
  intro h1 h2 s hs hs' v hv hL
  classical
  by_cases h : ∀ x y : Plane, x ≠ y →
    (s + 2) * ⟪x - y, v x - v y⟫_ℝ ^ 2 = ‖x - y‖ ^ 2 * ‖v x - v y‖ ^ 2
  · have hk := h1 s hs hs' v h
    refine ⟨0, fun f g => ?_⟩
    rw [weak_inner]
    simp [singularIntegral, hk]
  · push Not at h
    obtain ⟨A, C, hC, hA⟩ := h2 s hs hs' v hv hL h
    obtain ⟨B, hB⟩ := represent_pairing A C hC (fun f g => (hA f g).2)
    refine ⟨B, fun f g => ?_⟩
    rw [weak_inner, hB, (hA f g).1]

end OMA.R_mo_382656_R1
