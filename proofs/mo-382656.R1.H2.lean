import OMAReductions.R_mo_382656_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-382656.lean (author @Xingkai98)
-- The merged proof of the full statement, unchanged except that its final theorem is renamed.
-- Tail: with the root's bounded operator B, A g f := <testToL2 g, B (testToL2 f)> and C := ||B||.

/- Crux. For every smooth compactly supported symmetric kernel k : Plane × Plane → ℂ,
every two directions a, b : Plane with D = ∂_a + i ∂_b, and every pair of smooth functions u, w : Plane → ℂ,
the integral of k(x,y) D u(x) D w(y) over the product Lebesgue measure is
minus one half the integral of
D_x D_y k(x,y) (u(x) - u(y)) (w(x) - w(y)).
This directional form of the symmetrization in Rosenzweig–Serfaty, Section 4.4,
uses the same direction in both variables. -/

open OMA.S_mo_382656 MeasureTheory MeasureTheory.Measure
open scoped ContDiff FourierTransform Topology NNReal

noncomputable section

private def directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E × E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x d.1 + Complex.I * fderiv ℝ f x d.2

private def liftFst (d : Plane × Plane) : (Plane × Plane) × (Plane × Plane) :=
  ((d.1, 0), (d.2, 0))

private def liftSnd (d : Plane × Plane) : (Plane × Plane) × (Plane × Plane) :=
  ((0, d.1), (0, d.2))

private lemma smooth_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E × E} {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directional d f) := by
  have h (e : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x e) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact (h d.1).add (contDiff_const.mul (h d.2))

private lemma compact_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E × E} {f : E → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (directional d f) := by
  exact (hf.fderiv_apply ℝ d.1).add ((hf.fderiv_apply ℝ d.2).mul_left (f := fun _ => Complex.I))

private lemma compact_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ]
    {d : E × E} {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfcomp : HasCompactSupport f) :
    (∫ x, f x * directional d g x ∂μ) = -(∫ x, directional d f x * g x ∂μ) := by
  have hfd (e : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x e) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hgd (e : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ g x e) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hfi (e : E) : Integrable (fun x => fderiv ℝ f x e * g x) μ :=
    ((hfd e).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hfcomp.fderiv_apply ℝ e).mul_right
  have hgi (e : E) : Integrable (fun x => f x * fderiv ℝ g x e) μ :=
    (hf.continuous.mul (hgd e).continuous).integrable_of_hasCompactSupport hfcomp.mul_right
  have hi : Integrable (fun x => f x * g x) μ :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfcomp.mul_right
  have hip (e : E) : (∫ x, f x * fderiv ℝ g x e ∂μ) =
      -(∫ x, fderiv ℝ f x e * g x ∂μ) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hfi e) (hgi e) hi
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  have hL (x : E) : f x * directional d g x =
      f x * fderiv ℝ g x d.1 + Complex.I * (f x * fderiv ℝ g x d.2) := by
    unfold directional
    ring
  have hR (x : E) : directional d f x * g x =
      fderiv ℝ f x d.1 * g x + Complex.I * (fderiv ℝ f x d.2 * g x) := by
    unfold directional
    ring
  simp_rw [hL, hR]
  rw [integral_add (hgi _) ((hgi _).const_mul _),
    integral_add (hfi _) ((hfi _).const_mul _), integral_const_mul, integral_const_mul,
    hip, hip]
  ring

private lemma directional_fst (d : (Plane × Plane) × (Plane × Plane)) (f : Plane → ℂ)
    (hf : ContDiff ℝ ∞ f) (p : Plane × Plane) :
    directional d (fun z : Plane × Plane => f z.1) p = directional (d.1.1, d.2.1) f p.1 := by
  unfold directional
  change (fderiv ℝ (f ∘ Prod.fst) p) d.1 +
    Complex.I * (fderiv ℝ (f ∘ Prod.fst) p) d.2 = _
  simp only [fderiv_comp p (hf.differentiable (by simp) _) differentiableAt_fst,
    fderiv_fst, ContinuousLinearMap.comp_apply]
  rfl

private lemma directional_snd (d : (Plane × Plane) × (Plane × Plane)) (f : Plane → ℂ)
    (hf : ContDiff ℝ ∞ f) (p : Plane × Plane) :
    directional d (fun z : Plane × Plane => f z.2) p = directional (d.1.2, d.2.2) f p.2 := by
  unfold directional
  change (fderiv ℝ (f ∘ Prod.snd) p) d.1 +
    Complex.I * (fderiv ℝ (f ∘ Prod.snd) p) d.2 = _
  simp only [fderiv_comp p (hf.differentiable (by simp) _) differentiableAt_snd,
    fderiv_snd, ContinuousLinearMap.comp_apply]
  rfl

private lemma directional_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (x : E) : directional (0,0) f x = 0 := by
  simp [directional]

private lemma directional_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E × E) {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : E) :
    directional d (fun z => f z + g z) p = directional d f p + directional d g p := by
  unfold directional
  rw [fderiv_fun_add (hf.differentiable (by simp) _)
    (hg.differentiable (by simp) _)]
  simp only [ContinuousLinearMap.add_apply]
  ring

private lemma directional_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E × E) {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : E) :
    directional d (fun z => f z - g z) p = directional d f p - directional d g p := by
  unfold directional
  rw [fderiv_fun_sub (hf.differentiable (by simp) _)
    (hg.differentiable (by simp) _)]
  simp only [ContinuousLinearMap.sub_apply]
  ring

private lemma directional_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E × E) {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : E) :
    directional d (fun z => f z * g z) p =
      f p * directional d g p + g p * directional d f p := by
  unfold directional
  rw [fderiv_fun_mul (hf.differentiable (by simp) _)
    (hg.differentiable (by simp) _)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma directional_difference_form (d : Plane × Plane)
    (k : Plane × Plane → ℂ) (u w : Plane → ℂ)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hks : ∀ x y, k (x,y) = k (y,x))
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    (∫ p : Plane × Plane, k p * directional d u p.1 * directional d w p.2) =
      -(1 / 2 : ℂ) * ∫ p : Plane × Plane,
        directional (liftFst d) (directional (liftSnd d) k) p *
          ((u p.1 - u p.2) * (w p.1 - w p.2)) := by
  let μ : Measure (Plane × Plane) := (volume : Measure Plane).prod volume
  let P : (Plane × Plane) → ℂ := fun p => (u p.1 - u p.2) * (w p.1 - w p.2)
  have huf : ContDiff ℝ ∞ (fun p : Plane × Plane => u p.1) := hu.comp contDiff_fst
  have hus : ContDiff ℝ ∞ (fun p : Plane × Plane => u p.2) := hu.comp contDiff_snd
  have hwf : ContDiff ℝ ∞ (fun p : Plane × Plane => w p.1) := hw.comp contDiff_fst
  have hws : ContDiff ℝ ∞ (fun p : Plane × Plane => w p.2) := hw.comp contDiff_snd
  have hU : ContDiff ℝ ∞ (fun p : Plane × Plane => u p.1 - u p.2) :=
    (hu.comp contDiff_fst).sub (hu.comp contDiff_snd)
  have hW : ContDiff ℝ ∞ (fun p : Plane × Plane => w p.1 - w p.2) :=
    (hw.comp contDiff_fst).sub (hw.comp contDiff_snd)
  have hP : ContDiff ℝ ∞ P := hU.mul hW
  have hfirst : directional (liftFst d) P = fun p =>
      (u p.1 - u p.2) * directional d w p.1 +
        (w p.1 - w p.2) * directional d u p.1 := by
    funext p
    unfold P
    rw [directional_mul _ hU hW]
    rw [directional_sub _ hwf hws,
      directional_sub _ huf hus]
    simp only [directional_fst _ _ hu, directional_fst _ _ hw, directional_snd _ _ hu,
      directional_snd _ _ hw, liftFst, liftSnd, Prod.fst, Prod.snd, Prod.mk.eta, directional_zero, sub_zero]
  have hsecond (p : Plane × Plane) :
      directional (liftSnd d) (directional (liftFst d) P) p =
        -(directional d u p.1 * directional d w p.2 +
          directional d u p.2 * directional d w p.1) := by
    have hdw : ContDiff ℝ ∞ (fun p : Plane × Plane => directional d w p.1) :=
      (smooth_directional hw).comp contDiff_fst
    have hdu : ContDiff ℝ ∞ (fun p : Plane × Plane => directional d u p.1) :=
      (smooth_directional hu).comp contDiff_fst
    rw [hfirst, directional_add _ (hU.mul hdw) (hW.mul hdu),
      directional_mul _ hU hdw, directional_mul _ hW hdu]
    rw [directional_sub _ huf hus,
      directional_sub _ hwf hws]
    simp only [directional_fst _ _ (smooth_directional hu),
      directional_fst _ _ (smooth_directional hw), directional_fst _ _ hu,
      directional_fst _ _ hw, directional_snd _ _ hu, directional_snd _ _ hw,
      liftFst, liftSnd, Prod.fst, Prod.snd, Prod.mk.eta, directional_zero, mul_zero, zero_add, zero_sub]
    ring
  have hparts :
      (∫ p, k p * directional (liftSnd d) (directional (liftFst d) P) p ∂μ) =
        ∫ p, directional (liftFst d) (directional (liftSnd d) k) p * P p ∂μ := by
    rw [compact_ibp hk (smooth_directional hP) hkc,
      compact_ibp (smooth_directional hk) hP (compact_directional hkc), neg_neg]
  let F : Plane × Plane → ℂ := fun p => k p * directional d u p.1 * directional d w p.2
  have hF : Integrable F μ :=
    ((hk.continuous.mul ((smooth_directional hu).continuous.comp continuous_fst)).mul
      ((smooth_directional hw).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        hkc.mul_right.mul_right
  have hswap : (∫ p, F p.swap ∂μ) = ∫ p, F p ∂μ := integral_prod_swap F
  have hcalc (p : Plane × Plane) :
      k p * directional (liftSnd d) (directional (liftFst d) P) p = -(F p + F p.swap) := by
    rw [hsecond]
    dsimp [F]
    have h : k p.swap = k p := (hks p.2 p.1)
    rw [h]
    ring
  simp_rw [hcalc, integral_neg] at hparts
  have hFswap : Integrable (fun p => F p.swap) μ := hF.swap
  rw [integral_add hF hFswap, hswap] at hparts
  rw [volume_eq_prod]
  change (∫ p, F p ∂μ) = -(1 / 2 : ℂ) * (∫ p, _ ∂μ)
  rw [← hparts]
  ring

private lemma directional_difference_bound (d : Plane × Plane)
    (k : Plane × Plane → ℂ) (u w : Plane → ℂ)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hks : ∀ x y, k (x,y) = k (y,x))
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (a : Plane × Plane → ℝ) (ha : ∀ p, 0 ≤ a p)
    (hu₂ : MemLp (fun p : Plane × Plane => a p * ‖u p.1 - u p.2‖) 2 volume)
    (hw₂ : MemLp (fun p : Plane × Plane => a p * ‖w p.1 - w p.2‖) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ p : Plane × Plane, ‖directional (liftFst d) (directional (liftSnd d) k) p‖
      ≤ C * a p ^ 2) :
    ‖∫ p : Plane × Plane, k p * directional d u p.1 * directional d w p.2‖ ≤
      C / 2 * Real.sqrt (∫ p : Plane × Plane, (a p * ‖u p.1 - u p.2‖) ^ 2) *
        Real.sqrt (∫ p : Plane × Plane, (a p * ‖w p.1 - w p.2‖) ^ 2) := by
  let F : Plane × Plane → ℂ := fun p =>
    directional (liftFst d) (directional (liftSnd d) k) p *
      ((u p.1 - u p.2) * (w p.1 - w p.2))
  let A : Plane × Plane → ℝ := fun p => a p * ‖u p.1 - u p.2‖
  let W : Plane × Plane → ℝ := fun p => a p * ‖w p.1 - w p.2‖
  have hA (p) : 0 ≤ A p := mul_nonneg (ha p) (norm_nonneg _)
  have hW (p) : 0 ≤ W p := mul_nonneg (ha p) (norm_nonneg _)
  have hF : Integrable F := by
    have hcont : Continuous F := by
      exact (smooth_directional (smooth_directional hk)).continuous.mul
        (((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)).mul
         ((hw.continuous.comp continuous_fst).sub (hw.continuous.comp continuous_snd)))
    exact hcont.integrable_of_hasCompactSupport (compact_directional (compact_directional hkc)).mul_right
  have hAW : Integrable (fun p => A p * W p) := hu₂.integrable_mul hw₂
  have hmono : (∫ p, ‖F p‖) ≤ ∫ p, C * (A p * W p) := by
    apply integral_mono_ae hF.norm (hAW.const_mul C)
    filter_upwards [hbound] with p hp
    dsimp [F, A, W]
    simp only [norm_mul]
    calc
      _ ≤ (C * a p ^ 2) * (‖u p.1 - u p.2‖ * ‖w p.1 - w p.2‖) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by ring
  have hA₂ : MemLp A (ENNReal.ofReal 2) volume := by norm_num; exact hu₂
  have hW₂ : MemLp W (ENNReal.ofReal 2) volume := by norm_num; exact hw₂
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hA₂ hW₂
  simp only [Real.norm_of_nonneg (hA _), Real.norm_of_nonneg (hW _),
    Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  rw [directional_difference_form d k u w hk hkc hks hu hw, norm_mul]
  change ‖-(1 / 2 : ℂ)‖ * ‖∫ p, F p‖ ≤
    C / 2 * Real.sqrt (∫ p, A p ^ 2) * Real.sqrt (∫ p, W p ^ 2)
  have hhf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhf]
  calc
    _ ≤ (1 / 2) * ∫ p, ‖F p‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / 2) * ∫ p, C * (A p * W p) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (C / 2) * ∫ p, A p * W p := by rw [integral_const_mul]; ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

private lemma radial_min_integrable {s b : ℝ} (hs : 0 < s) (hsb : s < b) :
    Integrable (fun z : Plane => ‖z‖ ^ (-(s + 2)) * min 1 (‖z‖ ^ b)) := by
  let f : ℝ → ℝ := fun r => r ^ (-(s + 2)) * min 1 (r ^ b)
  change Integrable (fun z : Plane => f ‖z‖) volume
  rw [integrable_fun_norm_addHaar (volume : Measure Plane)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one, integrableOn_union]
  constructor
  · refine ((integrableOn_Ioc_iff_integrableOn_Ioo' (by simp)).2
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
        (show -1 < b - s - 1 by linarith))).congr_fun ?_ measurableSet_Ioc
    rintro r ⟨hr, hr₁⟩
    have hrb : r ^ b ≤ 1 := Real.rpow_le_one hr.le hr₁ (by linarith)
    dsimp [f]
    rw [min_eq_right hrb, ← Real.rpow_add hr]
    calc
      r ^ (b - s - 1) = r ^ ((1 : ℝ) + (-(s + 2) + b)) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
  · refine (integrableOn_Ioi_rpow_of_lt (a := -s - 1) (by linarith) zero_lt_one).congr_fun
      ?_ measurableSet_Ioi
    intro r hr
    have hrpos : 0 < r := zero_lt_one.trans hr
    have hrb : 1 ≤ r ^ b := Real.one_le_rpow hr.le (by linarith)
    dsimp [f]
    rw [min_eq_left hrb, mul_one]
    calc
      r ^ (-s - 1) = r ^ ((1 : ℝ) + -(s + 2)) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hrpos, Real.rpow_one]

private lemma radial_min_scale (s b : ℝ) {q : ℝ} (hq : 0 < q) :
    Integrable (fun z : Plane => ‖z‖ ^ (-(s + 2)) * min 1 (‖z‖ ^ b)) →
      Integrable (fun z : Plane => ‖z‖ ^ (-(s + 2)) * min 1 ((q * ‖z‖) ^ b)) ∧
      (∫ z : Plane, ‖z‖ ^ (-(s + 2)) * min 1 ((q * ‖z‖) ^ b)) =
        q ^ s * ∫ z : Plane, ‖z‖ ^ (-(s + 2)) * min 1 (‖z‖ ^ b) := by
  let f : Plane → ℝ := fun z => ‖z‖ ^ (-(s + 2)) * min 1 (‖z‖ ^ b)
  have hscale (z : Plane) :
      ‖z‖ ^ (-(s + 2)) * min 1 ((q * ‖z‖) ^ b) = q ^ (s + 2) * f (q • z) := by
    dsimp [f]
    simp only [norm_smul, Real.norm_of_nonneg hq.le]
    rw [← mul_assoc]
    apply congrArg (fun t : ℝ => t * min 1 ((q * ‖z‖) ^ b))
    rw [Real.mul_rpow hq.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hq,
      add_neg_cancel, Real.rpow_zero, one_mul]
  intro hf
  constructor
  · simp_rw [hscale]
    exact (hf.comp_smul hq.ne').const_mul _
  · simp_rw [hscale]
    rw [integral_const_mul, integral_comp_smul_of_nonneg volume f q (hR := hq.le)]
    simp only [smul_eq_mul, finrank_euclideanSpace_fin]
    rw [← mul_assoc, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
    congr 2 <;> ring

open scoped RealInnerProductSpace SchwartzMap

private def phase (z ξ : Plane) : ℂ :=
  Complex.exp (Complex.I * Complex.ofReal (2 * Real.pi * ⟪z, ξ⟫))

private lemma phase_sub_one_sq_le (z ξ : Plane) :
    ‖phase z ξ - 1‖ ^ 2 ≤ 4 * min 1 ((2 * Real.pi * ‖ξ‖ * ‖z‖) ^ 2) := by
  have h₁ : ‖phase z ξ - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖phase z ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = _ := by
        rw [phase, Complex.norm_exp_I_mul_ofReal, norm_one]
        norm_num
  have h₂ : ‖phase z ξ - 1‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖z‖ := by
    calc
      _ ≤ ‖(2 * Real.pi * ⟪z, ξ⟫ : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = (2 * Real.pi) * |⟪z, ξ⟫| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      _ ≤ (2 * Real.pi) * (‖z‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = _ := by ring
  rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · nlinarith [norm_nonneg (phase z ξ - 1)]
  · have h := pow_le_pow_left₀ (norm_nonneg (phase z ξ - 1)) h₂ 2
    nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖ * ‖z‖)]

private lemma phase_factor (u : 𝓢(Plane, ℂ)) (z ξ : Plane) :
    𝓕 (u.compSubConstCLM ℂ (-z) - u) ξ = (phase z ξ - 1) * 𝓕 u ξ := by
  have ht : ((u.compSubConstCLM ℂ (-z) : 𝓢(Plane, ℂ)) : Plane → ℂ) =
      (u : Plane → ℂ) ∘ (fun x => x + z) := by
    funext x
    simp [Function.comp_apply]
  have hf : 𝓕 (u.compSubConstCLM ℂ (-z) - u) =
      𝓕 (u.compSubConstCLM ℂ (-z)) - 𝓕 u :=
    (FourierTransform.fourierₗ ℂ 𝓢(Plane, ℂ)).map_sub _ _
  rw [hf]
  simp only [SchwartzMap.sub_apply, SchwartzMap.fourier_coe]
  rw [ht]
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ Plane)
    ((u : Plane → ℂ) ∘ fun x => x + z) ξ - _ = _
  rw [VectorFourier.fourierIntegral_comp_add_right]
  simp only [innerₗ_apply_apply, Circle.smul_def, smul_eq_mul]
  rw [Real.fourierChar_apply, sub_mul, one_mul]
  unfold phase
  rw [mul_comm Complex.I]
  rfl

private lemma schwartz_slice_energy (u : 𝓢(Plane, ℂ)) (z : Plane) :
    (∫ x : Plane, ‖u (x + z) - u x‖ ^ 2) =
      ∫ ξ : Plane, ‖phase z ξ - 1‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
  let w : 𝓢(Plane, ℂ) := u.compSubConstCLM ℂ (-z) - u
  calc
    _ = ∫ x : Plane, ‖w x‖ ^ 2 := by simp [w]
    _ = ∫ ξ : Plane, ‖𝓕 w ξ‖ ^ 2 := (SchwartzMap.integral_norm_sq_fourier w).symm
    _ = _ := by simp only [w, phase_factor, norm_mul, mul_pow]

private def energyConstant (s : ℝ) : ℝ :=
  4 * ∫ z : Plane, ‖z‖ ^ (-(s + 2)) * min 1 (‖z‖ ^ (2 : ℝ))

private lemma energyConstant_nonneg (s : ℝ) : 0 ≤ energyConstant s := by
  refine mul_nonneg (by positivity) (integral_nonneg fun z => ?_)
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (by norm_num)
    (Real.rpow_nonneg (norm_nonneg _) _))

private lemma phase_energy {s : ℝ} (hs : 0 < s) (hs₂ : s < 2) (ξ : Plane) :
    Integrable (fun z : Plane => ‖z‖ ^ (-(s + 2)) * ‖phase z ξ - 1‖ ^ 2) ∧
      (∫ z : Plane, ‖z‖ ^ (-(s + 2)) * ‖phase z ξ - 1‖ ^ 2) ≤
        energyConstant s * (2 * Real.pi * ‖ξ‖) ^ s := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [phase, Real.zero_rpow hs.ne']
  let q := 2 * Real.pi * ‖ξ‖
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨hdom, hscale⟩ := radial_min_scale s 2 hq (radial_min_integrable hs hs₂)
  have hdom' := hdom.const_mul 4
  have hm : Measurable (fun z : Plane => ‖z‖ ^ (-(s + 2)) * ‖phase z ξ - 1‖ ^ 2) := by
    unfold phase
    fun_prop
  have hle (z : Plane) :
      ‖z‖ ^ (-(s + 2)) * ‖phase z ξ - 1‖ ^ 2 ≤
        4 * (‖z‖ ^ (-(s + 2)) * min 1 ((q * ‖z‖) ^ (2 : ℝ))) := by
    rw [mul_left_comm 4, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (phase_sub_one_sq_le z ξ)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hnon (z : Plane) : 0 ≤ ‖z‖ ^ (-(s + 2)) * ‖phase z ξ - 1‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hi := hdom'.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (hnon z)]
    exact hle z)
  refine ⟨hi, (integral_mono hi hdom' hle).trans_eq ?_⟩
  rw [integral_const_mul, hscale, energyConstant]
  ring

private lemma schwartz_difference_energy {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    (u : 𝓢(Plane, ℂ))
    (hu : Integrable (fun ξ : Plane => (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u ξ‖ ^ 2)) :
    Integrable (fun p : Plane × Plane => ‖p.1 - p.2‖ ^ (-(s + 2)) *
      ‖u p.1 - u p.2‖ ^ 2) ∧
      (∫ p : Plane × Plane, ‖p.1 - p.2‖ ^ (-(s + 2)) * ‖u p.1 - u p.2‖ ^ 2) ≤
        energyConstant s * ∫ ξ : Plane, (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u ξ‖ ^ 2 := by
  let μ : Measure Plane := volume
  let a : Plane → ℝ := fun z => ‖z‖ ^ (-(s + 2))
  let S : Plane × Plane → ℝ :=
    fun p => a p.1 * ‖phase p.1 p.2 - 1‖ ^ 2 * ‖𝓕 u p.2‖ ^ 2
  let T : Plane × Plane → ℝ := fun p => a p.1 * ‖u (p.2 + p.1) - u p.2‖ ^ 2
  let E : Plane × Plane → ℝ := fun p => a (p.1 - p.2) * ‖u p.1 - u p.2‖ ^ 2
  let G : Plane → ℝ := fun ξ => energyConstant s * ((2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u ξ‖ ^ 2)
  have hS₀ (p : Plane × Plane) : 0 ≤ S p :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) (sq_nonneg _)
  have hT₀ (p : Plane × Plane) : 0 ≤ T p :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hmS : AEStronglyMeasurable S (μ.prod μ) := by
    have hFu : Continuous ((𝓕 u : 𝓢(Plane, ℂ)) : Plane → ℂ) := (𝓕 u).continuous
    apply Measurable.aestronglyMeasurable
    unfold S a phase
    fun_prop
  have hmT : AEStronglyMeasurable T (μ.prod μ) := by
    have hcont : Continuous (u : Plane → ℂ) := u.continuous
    apply Measurable.aestronglyMeasurable
    unfold T a
    fun_prop
  have hmE : AEStronglyMeasurable E (μ.prod μ) := by
    have hcont : Continuous (u : Plane → ℂ) := u.continuous
    apply Measurable.aestronglyMeasurable
    unfold E a
    fun_prop
  have hG : Integrable G μ := hu.const_mul _
  have hSbound (ξ : Plane) : (∫ z, S (z, ξ) ∂μ) ≤ G ξ := by
    change (∫ z, (a z * ‖phase z ξ - 1‖ ^ 2) * ‖𝓕 u ξ‖ ^ 2 ∂μ) ≤ G ξ
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (phase_energy hs hs₂ ξ).2 (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  have hSn (z ξ : Plane) : ‖S (z, ξ)‖ = S (z, ξ) := Real.norm_of_nonneg (hS₀ _)
  have hTn (z x : Plane) : ‖T (z, x)‖ = T (z, x) := Real.norm_of_nonneg (hT₀ _)
  have hS : Integrable S (μ.prod μ) := by
    apply (integrable_prod_iff' hmS).2
    constructor
    · exact Filter.Eventually.of_forall fun ξ =>
        (phase_energy hs hs₂ ξ).1.mul_const (‖𝓕 u ξ‖ ^ 2)
    · simp_rw [hSn]
      refine hG.mono' hmS.prod_swap.integral_prod_right' (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg (fun z => hS₀ (z, ξ)))]
      exact hSbound ξ
  have hslice (z : Plane) : (∫ x, T (z, x) ∂μ) = ∫ ξ, S (z, ξ) ∂μ := by
    change (∫ x, a z * ‖u (x + z) - u x‖ ^ 2 ∂μ) =
      ∫ ξ, (a z * ‖phase z ξ - 1‖ ^ 2) * ‖𝓕 u ξ‖ ^ 2 ∂μ
    simp_rw [mul_assoc, integral_const_mul]
    rw [schwartz_slice_energy]
  have hT : Integrable T (μ.prod μ) := by
    apply (integrable_prod_iff hmT).2
    constructor
    · refine Filter.Eventually.of_forall fun z => ?_
      let w : 𝓢(Plane, ℂ) := u.compSubConstCLM ℂ (-z) - u
      have hw := (memLp_two_iff_integrable_sq_norm (w.memLp 2).1).1 (w.memLp 2)
      simpa [T, w] using hw.const_mul (a z)
    · simp_rw [hTn, hslice]
      exact hS.integral_prod_left
  let P : Plane × Plane ≃ᵐ Plane × Plane :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := by change Measurable (fun p : Plane × Plane => (p.1 + p.2, p.2)); fun_prop
      measurable_invFun := by change Measurable (fun p : Plane × Plane => (p.1 - p.2, p.2)); fun_prop }
  have hP : MeasurePreserving P (μ.prod μ) (μ.prod μ) :=
    measurePreserving_swap.comp (measurePreserving_prod_add_swap_right μ μ)
  have hPE (p : Plane × Plane) : E (P p) = T p := by
    simp [E, T, P, add_comm p.2 p.1]
  have hPE' : E ∘ P = T := funext hPE
  have hE : Integrable E (μ.prod μ) :=
    (hP.integrable_comp hmE).1 (hPE'.symm ▸ hT)
  rw [volume_eq_prod]
  refine ⟨hE, ?_⟩
  change (∫ p, E p ∂μ.prod μ) ≤ _
  calc
    _ = ∫ p, E (P p) ∂μ.prod μ := (hP.integral_comp' E).symm
    _ = ∫ p, T p ∂μ.prod μ := by simp_rw [hPE]
    _ = ∫ p, S p ∂μ.prod μ := by rw [integral_prod _ hT, integral_prod _ hS]; simp_rw [hslice]
    _ ≤ ∫ ξ, G ξ ∂μ := by
      rw [integral_prod_symm _ hS]
      exact integral_mono hS.integral_prod_right hG hSbound
    _ = _ := integral_const_mul _ _

private def planeDir : Plane × Plane :=
  (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)

private def planeSymbol (ξ : Plane) : ℂ :=
  (Complex.ofReal (2 * Real.pi) * Complex.I) * (ξ 0 + Complex.I * ξ 1)

private lemma planeSymbol_norm (ξ : Plane) :
    ‖planeSymbol ξ‖ = 2 * Real.pi * ‖ξ‖ := by
  have hnorm : ‖((ξ 0 : ℝ) : ℂ) + Complex.I * (ξ 1 : ℝ)‖ = ‖ξ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [planeSymbol, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity),
    Complex.norm_I, mul_one, hnorm]

open scoped LineDeriv

private lemma directional_fourierInv (f : 𝓢(Plane, ℂ)) :
    directional planeDir ((𝓕⁻ f : 𝓢(Plane, ℂ)) : Plane → ℂ) =
      𝓕⁻ (fun ξ : Plane => planeSymbol ξ * f ξ) := by
  let F (m : Plane) := (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) f
  have hF (m : Plane) : (∂_{m} (𝓕⁻ f) : 𝓢(Plane, ℂ)) = 𝓕⁻ (F m) :=
    SchwartzMap.lineDerivOp_fourierInv_eq f m
  let J : 𝓢(Plane, ℂ) := F planeDir.1 + Complex.I • F planeDir.2
  have hJ (ξ : Plane) : J ξ = planeSymbol ξ * f ξ := by
    have htemp (m : Plane) : (inner ℝ · m).HasTemperateGrowth :=
      ((innerSL ℝ).flip m).hasTemperateGrowth
    have hFm (m : Plane) : F m ξ =
        (2 * Real.pi * Complex.I) * (Complex.ofReal ⟪ξ, m⟫ * f ξ) := by
      unfold F
      rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply (htemp m)]
      simp [Complex.real_smul, smul_eq_mul]
    simp only [J, SchwartzMap.add_apply, SchwartzMap.smul_apply, hFm, planeDir, Prod.fst,
      Prod.snd, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
      planeSymbol, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have h : (𝓕⁻ J : 𝓢(Plane, ℂ)) =
      𝓕⁻ (F planeDir.1) + Complex.I • 𝓕⁻ (F planeDir.2) := by simp [J]
  funext x
  rw [← funext hJ, ← SchwartzMap.fourierInv_coe, h]
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, ← hF,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, directional]

private def differenceWeight (s : ℝ) (p : Plane × Plane) : ℝ :=
  Real.sqrt (‖p.1 - p.2‖ ^ (-(s + 2)))

private lemma differenceWeight_sq (s : ℝ) (p : Plane × Plane) :
    differenceWeight s p ^ 2 = ‖p.1 - p.2‖ ^ (-(s + 2)) :=
  Real.sq_sqrt (Real.rpow_nonneg (norm_nonneg _) _)

private lemma compact_kernel_schwartz_bound {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    (k : Plane × Plane → ℂ) (u w : 𝓢(Plane, ℂ))
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hks : ∀ x y, k (x,y) = k (y,x)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ p : Plane × Plane,
      ‖directional (liftFst planeDir) (directional (liftSnd planeDir) k) p‖ ≤
        C * ‖p.1 - p.2‖ ^ (-(s + 2)))
    (hu : Integrable (fun ξ : Plane => (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u ξ‖ ^ 2))
    (hw : Integrable (fun ξ : Plane => (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 w ξ‖ ^ 2)) :
    ‖∫ p : Plane × Plane, k p * directional planeDir u p.1 * directional planeDir w p.2‖ ≤
      C / 2 * Real.sqrt (energyConstant s *
        ∫ ξ : Plane, (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u ξ‖ ^ 2) *
      Real.sqrt (energyConstant s *
        ∫ ξ : Plane, (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 w ξ‖ ^ 2) := by
  have hweight (p : Plane × Plane) : 0 ≤ differenceWeight s p := Real.sqrt_nonneg _
  have hdiff (a : 𝓢(Plane, ℂ))
      (ha : Integrable (fun ξ : Plane => (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 a ξ‖ ^ 2)) :
      MemLp (fun p : Plane × Plane => differenceWeight s p * ‖a p.1 - a p.2‖) 2 volume ∧
        (∫ p : Plane × Plane, (differenceWeight s p * ‖a p.1 - a p.2‖) ^ 2) ≤
          energyConstant s * ∫ ξ : Plane, (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 a ξ‖ ^ 2 := by
    have hcont : Continuous (a : Plane → ℂ) := a.continuous
    have hm : AEStronglyMeasurable
        (fun p : Plane × Plane => differenceWeight s p * ‖a p.1 - a p.2‖) volume := by
      apply Measurable.aestronglyMeasurable
      unfold differenceWeight
      fun_prop
    rw [memLp_two_iff_integrable_sq hm]
    simp_rw [mul_pow, differenceWeight_sq]
    exact schwartz_difference_energy hs hs₂ a ha
  obtain ⟨hu₂, hub⟩ := hdiff u hu
  obtain ⟨hw₂, hwb⟩ := hdiff w hw
  have hk₂ : ∀ᵐ p : Plane × Plane,
      ‖directional (liftFst planeDir) (directional (liftSnd planeDir) k) p‖ ≤
        C * differenceWeight s p ^ 2 := by simpa only [differenceWeight_sq] using hbound
  refine (directional_difference_bound planeDir k u w hk hkc hks
    (u.smooth ⊤) (w.smooth ⊤) (differenceWeight s) hweight hu₂ hw₂ hC hk₂).trans ?_
  gcongr <;> positivity

private lemma iteratedFDeriv_smul_input {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {q c : ℝ} (hq : q ≠ 0) {j : ℕ} {x : E}
    (hG : (fun z => G (q • z)) =ᶠ[𝓝 x] (fun z => c • G z))
    (hx : ContDiffAt ℝ j G x) (m : Fin j → E) :
    iteratedFDeriv ℝ j G (q • x) (fun i => q • m i) =
      c • iteratedFDeriv ℝ j G x m := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 q hq)
  have hA (z : E) : A z = q • z := rfl
  have hcomp : iteratedFDeriv ℝ j (G ∘ A) x =
      iteratedFDeriv ℝ j (fun z => c • G z) x :=
    (hG.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  have h := A.iteratedFDerivWithin_comp_right G (s := Set.univ) uniqueDiffOn_univ
    (x := x) (Set.mem_univ _) j
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, hcomp,
    iteratedFDeriv_const_smul_apply' hx] at h
  have he := congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F => B m) h
  simpa only [ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    hA] using he.symm

private lemma iteratedFDeriv_norm_smul_input {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {q α : ℝ} (hq : 0 < q) {j : ℕ} {x : E}
    (hG : (fun z => G (q • z)) =ᶠ[𝓝 x] (fun z => q ^ α • G z))
    (hx : ContDiffAt ℝ j G x) :
    ‖iteratedFDeriv ℝ j G (q • x)‖ = q ^ (α - j) * ‖iteratedFDeriv ℝ j G x‖ := by
  have h : q ^ j • iteratedFDeriv ℝ j G (q • x) = q ^ α • iteratedFDeriv ℝ j G x := by
    ext m
    have hm := iteratedFDeriv_smul_input hq.ne' hG hx m
    rw [ContinuousMultilinearMap.map_smul_univ (c := fun _ => q)] at hm
    simpa using hm
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hq.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)] at hn
  apply (mul_left_cancel₀ (pow_ne_zero j hq.ne'))
  rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hq]
  rw [show (j : ℝ) + (α - j) = α by ring]
  exact_mod_cast hn

private lemma nat_le_smooth (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma smooth_add_nat (j : ℕ) : ∞ + (j : ℕ∞ω) ≤ ∞ := by
  change (↑(⊤ : ℕ∞) : ℕ∞ω) + ↑(j : ℕ∞) ≤ _
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

private lemma contDiffAt_rieszPotential (s : ℝ) {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (rieszPotential s) z := by
  have hsquare : ContDiffAt ℝ ∞ (fun x : Plane => ‖x‖ ^ 2) z :=
    (contDiff_norm_sq (𝕜 := ℝ)).contDiffAt
  have hpow := hsquare.rpow_const_of_ne (p := -s / 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have he (x : Plane) : (‖x‖ ^ 2) ^ (-s / 2) = ‖x‖ ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp_rw [he] at hpow
  exact contDiffAt_const.mul hpow

private lemma rieszPotential_smul (s : ℝ) (q : ℝ) (z : Plane) :
    rieszPotential s (q • z) = |q| ^ (-s) • rieszPotential s z := by
  rw [rieszPotential, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _), rieszPotential, smul_eq_mul]
  ring

private def rieszHessian (s : ℝ) (p : Plane × Plane) : ℝ :=
  iteratedFDeriv ℝ 2 (rieszPotential s) p.1 ![p.2, p.2]

private lemma rieszHessian_smul (s : ℝ) {q : ℝ} (hq : q ≠ 0) (p : Plane × Plane)
    (hp : p.1 ≠ 0) : rieszHessian s (q • p) = |q| ^ (-s) • rieszHessian s p := by
  have h := iteratedFDeriv_smul_input hq (Filter.Eventually.of_forall (rieszPotential_smul s q))
    ((contDiffAt_rieszPotential s hp).of_le (nat_le_smooth 2))
    (![p.2, p.2] : Fin 2 → Plane)
  have he : (fun i : Fin 2 => q • (![p.2, p.2] : Fin 2 → Plane) i) = ![q • p.2, q • p.2] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact h

private lemma kernel_eq_rieszHessian {s : ℝ} {v : Plane → Plane} {x y : Plane} (hxy : x ≠ y) :
    kernel s v x y = rieszHessian s (x - y, v x - v y) := by
  simp [kernel, hxy, rieszHessian]

private lemma kernel_symm (s : ℝ) (v : Plane → Plane) (x y : Plane) :
    kernel s v x y = kernel s v y x := by
  by_cases h : x = y
  · rw [h]
  rw [kernel_eq_rieszHessian h, kernel_eq_rieszHessian (Ne.symm h)]
  have he : (y - x, v y - v x) = (-1 : ℝ) • (x - y, v x - v y) := by
    simp [neg_sub]
  rw [he, rieszHessian_smul s (by norm_num) _ (sub_ne_zero.mpr h)]
  simp

private lemma contDiffAt_rieszHessian (s : ℝ) {p : Plane × Plane} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (rieszHessian s) p := by
  let M := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Plane) ℝ
  have heval (q : M × (Fin 2 → Plane)) :
      ContDiffAt ℝ ∞ (fun r : M × (Fin 2 → Plane) => r.1 r.2) q :=
    (ContinuousLinearMap.id ℝ M).analyticAt_uncurry_of_multilinear.contDiffAt
  have hderiv : ContDiffAt ℝ ∞ (fun q : Plane × Plane =>
      iteratedFDeriv ℝ 2 (rieszPotential s) q.1) p :=
    ((contDiffAt_rieszPotential s hp).iteratedFDeriv_right (m := ∞) (i := 2)
      (smooth_add_nat 2)).comp p contDiffAt_fst
  have hv (q : Plane × Plane) : (![q.2, q.2] : Fin 2 → Plane) = fun _ => q.2 := by
    funext i
    fin_cases i <;> rfl
  unfold rieszHessian
  simp_rw [hv]
  exact (heval _).comp p (hderiv.prodMk (contDiffAt_pi.2 fun _ => contDiffAt_snd))

private lemma rieszHessian_deriv_bound (s : ℝ) (L : ℝ≥0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Plane × Plane, p.1 ≠ 0 → ‖p.2‖ ≤ L * ‖p.1‖ →
      ‖iteratedFDeriv ℝ j (rieszHessian s) p‖ ≤ C * ‖p.1‖ ^ (-s - j) := by
  let K := Metric.sphere (0 : Plane) 1 ×ˢ Metric.closedBall (0 : Plane) (L : ℝ)
  let F (p : Plane × Plane) := ‖iteratedFDeriv ℝ j (rieszHessian s) p‖
  have hc : IsCompact K := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hk (p : Plane × Plane) (hp : p ∈ K) : ‖p.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hp.1
  have hf : ContinuousOn F K := by
    intro p hp
    have h0 : p.1 ≠ 0 := by intro he; have := hk p hp; simp [he] at this
    exact ((contDiffAt_rieszHessian s h0).continuousAt_iteratedFDeriv (nat_le_smooth j)).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hc.bddAbove_image hf
  refine ⟨max M 0, le_max_right _ _, fun p hp hl => ?_⟩
  let r := ‖p.1‖
  let u : Plane × Plane := r⁻¹ • p
  have hr : 0 < r := norm_pos_iff.mpr hp
  have hu : ‖u.1‖ = 1 := by
    change ‖r⁻¹ • p.1‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hu0 : u.1 ≠ 0 := by intro he; simp [he] at hu
  have huL : ‖u.2‖ ≤ L := by
    change ‖r⁻¹ • p.2‖ ≤ L
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hr.le)).trans_eq (by
      change r⁻¹ * ((L : ℝ) * r) = L
      rw [mul_left_comm, inv_mul_cancel₀ hr.ne', mul_one])
  have huK : u ∈ K := by
    exact ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hu,
      by simpa [Metric.mem_closedBall, dist_zero_right] using huL⟩
  have hFu : F u ≤ max M 0 := (hM ⟨u, huK, rfl⟩).trans (le_max_left _ _)
  have hlocal : (fun z => rieszHessian s (r • z)) =ᶠ[𝓝 u]
      (fun z => r ^ (-s) • rieszHessian s z) := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hu0] with z hz
    simpa only [abs_of_pos hr] using rieszHessian_smul s hr.ne' z hz
  have hscale := iteratedFDeriv_norm_smul_input hr hlocal
    ((contDiffAt_rieszHessian s hu0).of_le (nat_le_smooth j))
  have hre : r • u = p := by simp [u, smul_smul, hr.ne']
  rw [hre] at hscale
  rw [hscale, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left hFu (Real.rpow_nonneg hr.le _)

private lemma kernel_size_bound (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Plane, ‖kernel s v x y‖ ≤ C * ‖x - y‖ ^ (-s) := by
  obtain ⟨C, hC, h⟩ := rieszHessian_deriv_bound s L 0
  refine ⟨C, hC, fun x y => ?_⟩
  by_cases hxy : x = y
  · simpa only [kernel, if_pos hxy, norm_zero] using
      mul_nonneg hC (Real.rpow_nonneg (norm_nonneg (x - y)) (-s))
  have hp := h (x - y, v x - v y) (sub_ne_zero.mpr hxy)
    (by simpa only [dist_eq_norm] using hv.dist_le_mul x y)
  rw [kernel_eq_rieszHessian hxy]
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using hp

private def velocityGraph (v : Plane → Plane) (x : Plane) : Plane × Plane := (x, v x)

private lemma contDiff_velocityGraph {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (velocityGraph v) := contDiff_id.prodMk hv

private lemma norm_fderiv_velocityGraph {v : Plane → Plane} {L : ℝ≥0}
    (hv : LipschitzWith L v) (x : Plane) :
    ‖fderiv ℝ (velocityGraph v) x‖ ≤ max 1 (L : ℝ) := by
  have hLip : LipschitzWith (max 1 L) (velocityGraph v) := by
    exact (LipschitzWith.id : LipschitzWith 1 (id : Plane → Plane)).prodMk hv
  simpa only [NNReal.coe_max, NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hLip

private lemma partial_apply_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Plane × Plane → F} {x y a : Plane} (hH : DifferentiableAt ℝ H (x,y)) :
    fderiv ℝ H (x,y) (a,0) = fderiv ℝ (fun z => H (z,y)) x a := by
  let P : Plane → Plane × Plane := fun z => (z,y)
  have hP : HasFDerivAt P ((ContinuousLinearMap.id ℝ Plane).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have h := hH.hasFDerivAt.comp x hP
  change _ = fderiv ℝ (H ∘ P) x a
  rw [h.fderiv]
  simp

private lemma partial_apply_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Plane × Plane → F} {x y a : Plane} (hH : DifferentiableAt ℝ H (x,y)) :
    fderiv ℝ H (x,y) (0,a) = fderiv ℝ (fun z => H (x,z)) y a := by
  let P : Plane → Plane × Plane := fun z => (x,z)
  have hP : HasFDerivAt P ((0 : Plane →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ Plane)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have h := hH.hasFDerivAt.comp y hP
  change _ = fderiv ℝ (H ∘ P) y a
  rw [h.fderiv]
  simp

private lemma kernel_eventuallyEq_hessian (s : ℝ) (v : Plane → Plane) {p : Plane × Plane}
    (hp : p.1 ≠ p.2) :
    (fun q : Plane × Plane => kernel s v q.1 q.2) =ᶠ[𝓝 p]
      (fun q => rieszHessian s (velocityGraph v q.1 - velocityGraph v q.2)) := by
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp]
    with q hq
  exact kernel_eq_rieszHessian hq

private lemma contDiffAt_kernel (s : ℝ) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    {p : Plane × Plane} (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ ∞ (fun q : Plane × Plane => kernel s v q.1 q.2) p := by
  have h := contDiff_velocityGraph hv
  have hP := (h.comp contDiff_fst).sub (h.comp contDiff_snd)
  exact ((contDiffAt_rieszHessian s (sub_ne_zero.mpr hp)).comp p hP.contDiffAt).congr_of_eventuallyEq
    (kernel_eventuallyEq_hessian s v hp)

private lemma kernel_partial_snd (s : ℝ) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    {x y b : Plane} (hxy : x ≠ y) :
    fderiv ℝ (fun p : Plane × Plane => kernel s v p.1 p.2) (x,y) (0,b) =
      fderiv ℝ (rieszHessian s) (velocityGraph v x - velocityGraph v y)
        (-(fderiv ℝ (velocityGraph v) y b)) := by
  let J := velocityGraph v
  have hJ : Differentiable ℝ J := (contDiff_velocityGraph hv).differentiable (by simp)
  rw [(kernel_eventuallyEq_hessian s v (p := (x,y)) hxy).fderiv_eq]
  have hA := (contDiffAt_rieszHessian s (p := J x - J y) (sub_ne_zero.mpr hxy)).differentiableAt (by simp)
  have hP : Differentiable ℝ (fun q : Plane × Plane => J q.1 - J q.2) :=
    (hJ.comp differentiable_fst).sub (hJ.comp differentiable_snd)
  have hh := hA.hasFDerivAt.comp y ((hasFDerivAt_const (J x) y).sub (hJ y).hasFDerivAt)
  change HasFDerivAt (fun z => rieszHessian s (J x - J z)) _ y at hh
  change fderiv ℝ (rieszHessian s ∘ fun q : Plane × Plane => J q.1 - J q.2) (x,y) (0,b) = _
  rw [partial_apply_snd (hA.comp (x,y) (hP (x,y)))]
  change fderiv ℝ (fun z => rieszHessian s (J x - J z)) y b = _
  rw [hh.fderiv]
  simp [J]

private lemma kernel_mixed_apply (s : ℝ) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    {x y a b : Plane} (hxy : x ≠ y) :
    (fderiv ℝ (fun p : Plane × Plane =>
      fderiv ℝ (fun q : Plane × Plane => kernel s v q.1 q.2) p (0,b)) (x,y)) (a,0) =
      iteratedFDeriv ℝ 2 (rieszHessian s) (velocityGraph v x - velocityGraph v y)
        ![fderiv ℝ (velocityGraph v) x a, -(fderiv ℝ (velocityGraph v) y b)] := by
  let J := velocityGraph v
  let P := J x - J y
  let B := -(fderiv ℝ J y b)
  have hJ : Differentiable ℝ J := (contDiff_velocityGraph hv).differentiable (by simp)
  have hA : ContDiffAt ℝ ∞ (rieszHessian s) P :=
    contDiffAt_rieszHessian s (sub_ne_zero.mpr hxy)
  have hK := contDiffAt_kernel s hv (p := (x,y)) hxy
  have hF := (hK.fderiv_right (m := ∞) (smooth_add_nat 1)).clm_apply
    (g := fun _ => ((0,b) : Plane × Plane)) contDiffAt_const
  rw [partial_apply_fst (hF.differentiableAt (by simp))]
  have he : (fun z : Plane => fderiv ℝ (fun q : Plane × Plane => kernel s v q.1 q.2) (z,y) (0,b))
      =ᶠ[𝓝 x] (fun z => fderiv ℝ (rieszHessian s) (J z - J y) B) := by
    filter_upwards [continuous_id.continuousAt.eventually_ne hxy] with z hz
    exact kernel_partial_snd s hv hz
  rw [he.fderiv_eq]
  have hD := (hA.fderiv_right (m := ∞) (smooth_add_nat 1)).differentiableAt (by simp)
  have hh := (hD.hasFDerivAt.comp x ((hJ x).hasFDerivAt.sub (hasFDerivAt_const (J y) x))).clm_apply
    (hasFDerivAt_const B x)
  change HasFDerivAt (fun z => fderiv ℝ (rieszHessian s) (J z - J y) B) _ x at hh
  rw [hh.fderiv, iteratedFDeriv_two_apply]
  simp [P, B, J]

private lemma kernel_first_bound (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y b : Plane, x ≠ y →
      ‖fderiv ℝ (fun q : Plane × Plane => kernel s v q.1 q.2) (x,y) (0,b)‖ ≤
        C * ‖x - y‖ ^ (-s - 1) * ‖b‖ := by
  obtain ⟨C, hC, h⟩ := rieszHessian_deriv_bound s L 1
  let M : ℝ := max 1 L
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C * M, mul_nonneg hC hM, fun x y b hxy => ?_⟩
  let P : Plane × Plane := (x - y, v x - v y)
  let Q := fderiv ℝ (velocityGraph v) y b
  have hh := h P (sub_ne_zero.mpr hxy) (by
    change ‖v x - v y‖ ≤ L * ‖x - y‖
    simpa only [dist_eq_norm] using hL.dist_le_mul x y)
  rw [norm_iteratedFDeriv_one, Nat.cast_one] at hh
  have hQ : ‖Q‖ ≤ M * ‖b‖ := ((fderiv ℝ (velocityGraph v) y).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_velocityGraph hL y) (norm_nonneg _))
  rw [kernel_partial_snd s hv hxy]
  change ‖fderiv ℝ (rieszHessian s) P (-Q)‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ (rieszHessian s) P‖ * ‖Q‖ := by
      simpa only [norm_neg] using (fderiv ℝ (rieszHessian s) P).le_opNorm (-Q)
    _ ≤ (C * ‖x - y‖ ^ (-s - 1)) * (M * ‖b‖) := by
      exact mul_le_mul hh hQ (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma kernel_mixed_bound (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y a b : Plane, x ≠ y →
      ‖(fderiv ℝ (fun p : Plane × Plane =>
        fderiv ℝ (fun q : Plane × Plane => kernel s v q.1 q.2) p (0,b)) (x,y)) (a,0)‖ ≤
          C * ‖x - y‖ ^ (-(s + 2)) * (‖a‖ * ‖b‖) := by
  obtain ⟨C, hC, h⟩ := rieszHessian_deriv_bound s L 2
  let M : ℝ := max 1 L
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C * M ^ 2, by positivity, fun x y a b hxy => ?_⟩
  let P := velocityGraph v x - velocityGraph v y
  let A := fderiv ℝ (velocityGraph v) x a
  let B := -(fderiv ℝ (velocityGraph v) y b)
  let T := iteratedFDeriv ℝ 2 (rieszHessian s) P
  have hA : ‖A‖ ≤ M * ‖a‖ := ((fderiv ℝ (velocityGraph v) x).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_velocityGraph hL x) (norm_nonneg _))
  have hB : ‖B‖ ≤ M * ‖b‖ := by
    dsimp [B]
    rw [norm_neg]
    exact ((fderiv ℝ (velocityGraph v) y).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_velocityGraph hL y) (norm_nonneg _))
  have hT : ‖T‖ ≤ C * ‖x - y‖ ^ (-(s + 2)) := by
    have hdist : ‖P.2‖ ≤ L * ‖P.1‖ := by
      change ‖v x - v y‖ ≤ L * ‖x - y‖
      simpa only [dist_eq_norm] using hL.dist_le_mul x y
    have hh := h P (sub_ne_zero.mpr hxy) hdist
    change ‖T‖ ≤ C * ‖x - y‖ ^ (-s - (↑(2 : ℕ) : ℝ)) at hh
    rw [show -s - (↑(2 : ℕ) : ℝ) = -(s + 2) by push_cast; ring] at hh
    exact hh
  rw [kernel_mixed_apply s hv hxy]
  change ‖T ![A, B]‖ ≤ _
  calc
    _ ≤ ‖T‖ * (‖A‖ * ‖B‖) := by simpa [Fin.prod_univ_two] using T.le_opNorm ![A, B]
    _ ≤ (C * ‖x - y‖ ^ (-(s + 2))) * ((M * ‖a‖) * (M * ‖b‖)) := by gcongr
    _ = _ := by ring

private lemma measurable_kernel (s : ℝ) {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) :
    Measurable (fun p : Plane × Plane => kernel s v p.1 p.2) := by
  classical
  let U : Set (Plane × Plane) := {p | p.1 ≠ p.2}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_snd
  have hC : ContinuousOn (fun p : Plane × Plane => kernel s v p.1 p.2) U :=
    fun _ hp => (contDiffAt_kernel s hv hp).continuousAt.continuousWithinAt
  have he : U.piecewise (fun p : Plane × Plane => kernel s v p.1 p.2) (fun _ => 0) =
      (fun p : Plane × Plane => kernel s v p.1 p.2) := by
    funext p
    by_cases hp : p.1 = p.2 <;> simp [Set.piecewise, U, hp, kernel]
  rw [← he]
  exact hC.measurable_piecewise continuousOn_const hU.measurableSet

private lemma radial_kernel_le_one_add {s : ℝ} (hs : 0 < s) (r : ℝ) (hr : 0 ≤ r) :
    r ^ (-s) ≤ 1 + r ^ (-(s + 2)) * min 1 (r ^ (2 : ℝ)) := by
  rcases hr.eq_or_lt with hr₀ | hr₀
  · subst r
    simp [Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
  by_cases hr₁ : r ≤ 1
  · have he : r ^ (-(s + 2)) * min 1 (r ^ (2 : ℝ)) = r ^ (-s) := by
      rw [min_eq_right (Real.rpow_le_one hr hr₁ (by norm_num)), ← Real.rpow_add hr₀]
      congr 1
      ring
    rw [he]
    linarith
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hr₁) (by linarith)).trans
      (le_add_of_nonneg_right (by positivity))

private def planeBump : ContDiffBump (0 : Plane) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def truncatedKernel (R s : ℝ) (v : Plane → Plane) (p : Plane × Plane) : ℂ :=
  Complex.ofReal (planeBump (R⁻¹ • p.1) * planeBump (R⁻¹ • p.2) *
    (1 - planeBump (R • (p.1 - p.2))) * kernel s v p.1 p.2)

private lemma truncatedKernel_compactSupport {R s : ℝ} (hR : 0 < R) (v : Plane → Plane) :
    HasCompactSupport (truncatedKernel R s v) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Plane) (2 * R)).prod (isCompact_closedBall (0 : Plane) (2 * R)))
  intro p hp
  have hb (z : Plane) (hz : z ∉ Metric.closedBall (0 : Plane) (2 * R)) :
      planeBump (R⁻¹ • z) = 0 := by
    apply planeBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    change 2 ≤ R⁻¹ * ‖z‖
    rw [← div_eq_inv_mul, le_div_iff₀ hR]
    exact le_of_lt (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  constructor
  · by_contra h
    exact hp (by simp [truncatedKernel, hb p.1 h])
  · by_contra h
    exact hp (by simp [truncatedKernel, hb p.2 h])

private lemma truncatedKernel_symm (R s : ℝ) (v : Plane → Plane) (x y : Plane) :
    truncatedKernel R s v (x,y) = truncatedKernel R s v (y,x) := by
  have h : R • (y - x) = -(R • (x - y)) := by rw [← neg_sub, smul_neg]
  simp only [truncatedKernel, h, planeBump.neg]
  rw [kernel_symm s v x y, mul_comm (planeBump (R⁻¹ • x))]

private lemma truncatedKernel_smooth (R s : ℝ) {v : Plane → Plane}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (truncatedKernel R s v) := by
  have hb : ContDiff ℝ ∞ (planeBump : Plane → ℝ) := planeBump.contDiff
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 = p.2
  · have hlin : ContinuousAt (fun q : Plane × Plane => R • (q.1 - q.2)) p := by fun_prop
    have h0 : R • (p.1 - p.2) = 0 := by rw [hp, sub_self, smul_zero]
    have he₀ : ∀ᶠ z : Plane in 𝓝 (0 : Plane), planeBump z = 1 :=
      planeBump.eventuallyEq_one
    have he : ∀ᶠ z : Plane in 𝓝 (R • (p.1 - p.2)), planeBump z = 1 := by
      simpa only [h0] using he₀
    have he' : truncatedKernel R s v =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [hlin.eventually he] with q hq
      change planeBump (R • (q.1 - q.2)) = 1 at hq
      simp [truncatedKernel, hq]
    exact contDiffAt_const.congr_of_eventuallyEq he'
  · apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    have hA : ContDiff ℝ ∞ (fun q : Plane × Plane => planeBump (R⁻¹ • q.1)) :=
      hb.comp (by fun_prop)
    have hB : ContDiff ℝ ∞ (fun q : Plane × Plane => planeBump (R⁻¹ • q.2)) :=
      hb.comp (by fun_prop)
    have hU : ContDiff ℝ ∞ (fun q : Plane × Plane => planeBump (R • (q.1 - q.2))) :=
      hb.comp (by fun_prop)
    exact (((hA.mul hB).mul (contDiff_const.sub hU)).contDiffAt.mul (contDiffAt_kernel s hv hp))

private lemma truncatedKernel_norm_le (R s : ℝ) (v : Plane → Plane) (p : Plane × Plane) :
    ‖truncatedKernel R s v p‖ ≤ ‖kernel s v p.1 p.2‖ := by
  unfold truncatedKernel
  rw [Complex.norm_real, norm_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg planeBump.nonneg, Real.norm_of_nonneg planeBump.nonneg,
    Real.norm_of_nonneg (sub_nonneg.mpr planeBump.le_one)]
  have h₁ : planeBump (R⁻¹ • p.1) ≤ 1 := planeBump.le_one
  have h₂ : planeBump (R⁻¹ • p.2) ≤ 1 := planeBump.le_one
  have h₃ : 1 - planeBump (R • (p.1 - p.2)) ≤ 1 := sub_le_self _ planeBump.nonneg
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul h₁ h₂ planeBump.nonneg zero_le_one)
      h₃ (sub_nonneg.mpr planeBump.le_one) (by norm_num)) (norm_nonneg _)

private lemma truncatedKernel_eventually (s : ℝ) (v : Plane → Plane) (p : Plane × Plane) :
    ∀ᶠ R : ℝ in Filter.atTop, truncatedKernel R s v p = (kernel s v p.1 p.2 : ℂ) := by
  by_cases hp : p.1 = p.2
  · exact Filter.Eventually.of_forall (fun R => by simp [truncatedKernel, kernel, hp])
  have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  filter_upwards [Filter.eventually_ge_atTop (max 1 (max ‖p.1‖ (max ‖p.2‖ (2 / ‖p.1 - p.2‖))))] with R hR
  have hpos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have h (z : Plane) (hz : ‖z‖ ≤ R) : planeBump (R⁻¹ • z) = 1 := by
    apply planeBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    change R⁻¹ * ‖z‖ ≤ 1
    rw [← div_eq_inv_mul, div_le_one hpos]
    exact hz
  have h' : planeBump (R • (p.1 - p.2)) = 0 := by
    apply planeBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
    change 2 ≤ R * ‖p.1 - p.2‖
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hR)))
  have htop := (le_max_right _ _).trans hR
  simp [truncatedKernel, h', h p.1 ((le_max_left _ _).trans htop),
    h p.2 ((le_max_left _ _).trans ((le_max_right _ _).trans htop))]

private def partialD {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E) (f : E → F) (p : E) : F :=
  fderiv ℝ f p e

private structure JetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p e d : E) (A : ℝ) : Prop where
  value : ‖f p‖ ≤ A
  first : ‖partialD e f p‖ ≤ A
  second : ‖partialD d f p‖ ≤ A
  mixed : ‖partialD e (partialD d f) p‖ ≤ A

private lemma partialD_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}
    (hf : ContDiffAt ℝ ∞ f p) (e : E) : ContDiffAt ℝ ∞ (partialD e f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private lemma partialD_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {p : E}
    (h : f =ᶠ[𝓝 p] g) (e : E) : partialD e f =ᶠ[𝓝 p] partialD e g :=
  h.fderiv.fun_comp (fun A : E →L[ℝ] F => A e)

private lemma partialD_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p e : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialD e (fun z => f z * g z) p = f p * partialD e g p + partialD e f p * g p := by
  simp only [partialD, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma JetBound.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p e d : E} {A B : ℝ} (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) (hA : JetBound f p e d A) (hB : JetBound g p e d B) :
    JetBound (fun z => f z * g z) p e d (4 * A * B) := by
  have hA₀ := (norm_nonneg _).trans hA.value
  have hB₀ := (norm_nonneg _).trans hB.value
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  have hfd := (partialD_smooth hf d).differentiableAt (by simp)
  have hgd := (partialD_smooth hg d).differentiableAt (by simp)
  have hsum : (fun z => partialD d (fun w => f w * g w) z) =ᶠ[𝓝 p]
    (fun z => f z * partialD d g z + partialD d f z * g z) := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz hz'
    exact partialD_mul (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))
  have hsplit (F G : E → ℝ) (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
      partialD e (fun z => F z + G z) p = partialD e F p + partialD e G p := by
    simp [partialD, fderiv_fun_add hF hG]
  have hprod {x y : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) : ‖x * y‖ ≤ A * B := by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) hA₀
  have hone : A * B ≤ 4 * A * B := by nlinarith [mul_nonneg hA₀ hB₀]
  have htwo : A * B + A * B ≤ 4 * A * B := by nlinarith [mul_nonneg hA₀ hB₀]
  refine ⟨(hprod hA.value hB.value).trans hone, ?_, ?_, ?_⟩
  · rw [partialD_mul hf' hg']
    exact ((norm_add_le _ _).trans (add_le_add (hprod hA.value hB.first)
      (hprod hA.first hB.value))).trans htwo
  · rw [partialD_mul hf' hg']
    exact ((norm_add_le _ _).trans (add_le_add (hprod hA.value hB.second)
      (hprod hA.second hB.value))).trans htwo
  · rw [(partialD_congr hsum e).eq_of_nhds, hsplit (fun z => f z * partialD d g z) (fun z => partialD d f z * g z)
      (hf'.mul hgd) (hfd.mul hg'),
      partialD_mul hf' hgd, partialD_mul hfd hg']
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (hprod hA.value hB.mixed)
      (hprod hA.first hB.second))) ((norm_add_le _ _).trans
      (add_le_add (hprod hA.second hB.first) (hprod hA.mixed hB.value)))).trans ?_
    ring_nf
    rfl

private lemma JetBound.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p e d : E} {A : ℝ} (h : f =ᶠ[𝓝 p] g)
    (H : JetBound g p e d A) : JetBound f p e d A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.eq_of_nhds]
    exact H.value
  · rw [(partialD_congr h e).eq_of_nhds]
    exact H.first
  · rw [(partialD_congr h d).eq_of_nhds]
    exact H.second
  · rw [(partialD_congr (partialD_congr h d) e).eq_of_nhds]
    exact H.mixed

private lemma JetBound.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p e d : E) (c : ℝ) {A : ℝ} (h : ‖c‖ ≤ A) : JetBound (fun _ => c) p e d A := by
  have hz (a : E) : partialD a (fun _ => c) = fun _ => (0 : ℝ) := by
    funext q
    simp [partialD]
  refine ⟨h, ?_, ?_, ?_⟩
  · simpa [hz] using (norm_nonneg c).trans h
  · simpa [hz] using (norm_nonneg c).trans h
  · rw [hz]
    simpa [partialD] using (norm_nonneg c).trans h

private lemma partialD_iterated_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}
    (hf : ContDiffAt ℝ ∞ f p) (e d : E) :
    partialD e (partialD d f) p = iteratedFDeriv ℝ 2 f p ![e, d] := by
  rw [iteratedFDeriv_two_apply]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold partialD
  rw [(hf'.hasFDerivAt.clm_apply (hasFDerivAt_const d p)).fderiv]
  simp

set_option maxHeartbeats 1000000 in
private lemma planeBump_jet :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (b : ℝ) (z : Plane),
      ‖fderiv ℝ (fun x => b - planeBump x) z‖ ≤ A ∧
      ‖iteratedFDeriv ℝ 2 (fun x => b - planeBump x) z‖ ≤ A := by
  have hc : HasCompactSupport (planeBump : Plane → ℝ) := planeBump.hasCompactSupport
  have hs : ContDiff ℝ ∞ (planeBump : Plane → ℝ) := planeBump.contDiff
  have hB (n : ℕ) : ∃ C : ℝ, ∀ z : Plane,
      ‖iteratedFDeriv ℝ n (planeBump : Plane → ℝ) z‖ ≤ C :=
    (hc.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
      (hs.continuous_iteratedFDeriv (nat_le_smooth n))
  obtain ⟨A₁, hA₁⟩ := hB 1
  obtain ⟨A₂, hA₂⟩ := hB 2
  refine ⟨max 1 (max A₁ A₂), le_max_left _ _, fun b z => ?_⟩
  constructor
  · rw [fderiv_fun_sub (differentiableAt_const _) (hs.differentiable (by simp) z)]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_sub, norm_neg, ← norm_iteratedFDeriv_one]
    exact (hA₁ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  · let c : Plane → ℝ := Function.const Plane b
    have hc' : ContDiffAt ℝ (2 : ℕ) c z := contDiffAt_const
    have hs' : ContDiffAt ℝ (2 : ℕ) (planeBump : Plane → ℝ) z :=
      hs.contDiffAt.of_le (nat_le_smooth 2)
    change ‖iteratedFDeriv ℝ 2 (c - (planeBump : Plane → ℝ)) z‖ ≤ _
    have hz : iteratedFDeriv ℝ 2 c z = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Plane)
        (by decide : (2 : ℕ) ≠ 0) b) z
    rw [iteratedFDeriv_sub_apply hc' hs', hz, zero_sub, norm_neg]
    exact (hA₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma cutoff_jet_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] Plane) {p e d : E} {M A : ℝ} {g : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (hval : ‖g (T p)‖ ≤ A) (hg₁ : ‖fderiv ℝ g (T p)‖ ≤ A)
    (hg₂ : ‖iteratedFDeriv ℝ 2 g (T p)‖ ≤ A) (hM : 1 ≤ M)
    (he : ‖T e‖ ≤ M) (hd : ‖T d‖ ≤ M) :
    JetBound (g ∘ T) p e d (A * M ^ 2) := by
  have hA := (norm_nonneg _).trans hval
  have h₁ : ∀ z a, partialD a (g ∘ T) z = partialD (T a) g (T z) := by
    intro z a
    unfold partialD
    rw [fderiv_comp z (hg.differentiable (by simp) _) T.differentiableAt, T.fderiv]
    rfl
  have h₂ (a : E) (ha : ‖T a‖ ≤ M) : ‖partialD a (g ∘ T) p‖ ≤ A * M ^ 2 := by
    rw [h₁]
    refine ((fderiv ℝ g (T p)).le_opNorm (T a)).trans ?_
    exact (mul_le_mul hg₁ ha (norm_nonneg _) hA).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hA)
  refine ⟨hval.trans ?_, h₂ e he, h₂ d hd, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ M ^ 2 by nlinarith) hA
  · have h₃ : partialD d (g ∘ T) = partialD (T d) g ∘ T := funext fun z => h₁ z d
    rw [h₃, partialD, fderiv_comp p
      ((partialD_smooth hg.contDiffAt (T d)).differentiableAt (by simp))
      T.differentiableAt, T.fderiv, ContinuousLinearMap.comp_apply]
    change ‖partialD (T e) (partialD (T d) g) (T p)‖ ≤ _
    rw [partialD_iterated_two hg.contDiffAt]
    refine ((iteratedFDeriv ℝ 2 g (T p)).le_opNorm ![T e, T d]).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_two]
    exact mul_le_mul hg₂ (mul_le_mul he hd (norm_nonneg _) (zero_le_one.trans hM))
      (by positivity) hA

private lemma kernel_first_bound_fst (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y a : Plane, x ≠ y →
      ‖fderiv ℝ (fun q : Plane × Plane => kernel s v q.1 q.2) (x,y) (a,0)‖ ≤
        C * ‖x - y‖ ^ (-s - 1) * ‖a‖ := by
  obtain ⟨C, hC, h⟩ := kernel_first_bound s hv hL
  refine ⟨C, hC, fun x y a hxy => ?_⟩
  let K : Plane × Plane → ℝ := fun q => kernel s v q.1 q.2
  let T : (Plane × Plane) →L[ℝ] Plane × Plane :=
    (ContinuousLinearMap.snd ℝ Plane Plane).prod (ContinuousLinearMap.fst ℝ Plane Plane)
  have hsym : K = K ∘ T := funext fun q => kernel_symm s v q.1 q.2
  have hdiff : DifferentiableAt ℝ K (T (x,y)) :=
    (contDiffAt_kernel s hv (Ne.symm hxy)).differentiableAt (by simp)
  change ‖fderiv ℝ K (x,y) (a,0)‖ ≤ _
  rw [hsym, fderiv_comp _ hdiff T.differentiableAt, T.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, T, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst, Prod.snd, K, norm_sub_rev] using
    h y x a (Ne.symm hxy)

private lemma partialD_const_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p e : E}
    (hf : DifferentiableAt ℝ f p) (r : ℝ) :
    partialD e (fun z => r • f z) p = r • partialD e f p := by
  simp only [partialD, fderiv_fun_const_smul hf, ContinuousLinearMap.smul_apply]

private lemma kernel_jet_bound (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y a b : Plane), x ≠ y → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      let r := ‖x - y‖
      JetBound (fun q : Plane × Plane => kernel s v q.1 q.2)
        (x,y) (r • (a,0)) (r • (0,b)) (C * r ^ (-s)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := kernel_size_bound s hL
  obtain ⟨C₁, hC₁, h₁⟩ := kernel_first_bound_fst s hv hL
  obtain ⟨C₂, hC₂, h₂⟩ := kernel_first_bound s hv hL
  obtain ⟨C₃, hC₃, h₃⟩ := kernel_mixed_bound s hv hL
  let C := C₀ + C₁ + C₂ + C₃
  refine ⟨C, by positivity, fun x y a b hxy ha hb => ?_⟩
  let r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle' {t q : ℝ} (ht : t ≤ C) (hq₀ : 0 ≤ q) (hq : q ≤ 1) (ht₀ : 0 ≤ t) :
      t * r ^ (-s) * q ≤ C * r ^ (-s) := by
    simpa only [mul_one] using
      mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) hq
        hq₀ (by positivity : 0 ≤ C * r ^ (-s))
  have step₁ (t q D : ℝ) (hD : D ≤ t * r ^ (-s - 1) * q) :
      r * D ≤ t * r ^ (-s) * q := by
    refine (mul_le_mul_of_nonneg_left hD hr.le).trans_eq ?_
    have he : r ^ (-s - 1) * r = r ^ (-s) := by
      calc
        _ = r ^ (-s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hr, sub_add_cancel]
    rw [show r * (t * r ^ (-s - 1) * q) = t * (r ^ (-s - 1) * r) * q by ring, he]
  have step₂ (t q D : ℝ) (hD : D ≤ t * r ^ (-(s + 2)) * q) :
      r * (r * D) ≤ t * r ^ (-s) * q := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hr.le) hr.le).trans_eq ?_
    rw [show r * (r * (t * r ^ (-(s + 2)) * q)) = t * (r ^ (-(s + 2)) * r ^ (2 : ℕ)) * q by ring,
      ← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 3
    push_cast
    ring
  have hscale (e : Plane × Plane) (f : Plane × Plane → ℝ) :
      partialD (r • e) f = fun q => r • partialD e f q :=
    funext fun q => (fderiv ℝ f q).map_smul r e
  have hnorm (u : ℝ) : ‖r • u‖ = r * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  change JetBound _ _ (r • (a,0)) (r • (0,b)) _
  refine ⟨(h₀ x y).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)),
    ?_, ?_, ?_⟩
  · rw [hscale, hnorm]
    exact (step₁ C₁ _ _ (h₁ x y a hxy)).trans
      (hle' (by dsimp [C]; linarith) (norm_nonneg _) ha hC₁)
  · rw [hscale, hnorm]
    exact (step₁ C₂ _ _ (h₂ x y b hxy)).trans
      (hle' (by dsimp [C]; linarith) (norm_nonneg _) hb hC₂)
  · have hd := (partialD_smooth (contDiffAt_kernel s hv (p := (x,y)) hxy) (0,b)).differentiableAt
        (by simp)
    rw [hscale (0,b), hscale (a,0)]
    dsimp only
    rw [partialD_const_smul hd, hnorm, hnorm]
    refine (step₂ C₃ _ _ (h₃ x y a b hxy)).trans (hle' (by dsimp [C]; linarith)
      (by positivity) (by simpa only [mul_one] using mul_le_mul ha hb (norm_nonneg _) zero_le_one) hC₃)

private def cutFst (R : ℝ) : (Plane × Plane) →L[ℝ] Plane :=
  R⁻¹ • ContinuousLinearMap.fst ℝ Plane Plane

private def cutSnd (R : ℝ) : (Plane × Plane) →L[ℝ] Plane :=
  R⁻¹ • ContinuousLinearMap.snd ℝ Plane Plane

private def cutDiff (R : ℝ) : (Plane × Plane) →L[ℝ] Plane :=
  R • (ContinuousLinearMap.fst ℝ Plane Plane - ContinuousLinearMap.snd ℝ Plane Plane)

private lemma cutDiff_apply (R : ℝ) (p : Plane × Plane) :
    cutDiff R p = R • (p.1 - p.2) := rfl

private lemma outerCut_jet {A : ℝ} (hA : 1 ≤ A)
    (hjet : ∀ z : Plane,
      ‖fderiv ℝ (fun x => (0 : ℝ) - planeBump x) z‖ ≤ A ∧
      ‖iteratedFDeriv ℝ 2 (fun x => (0 : ℝ) - planeBump x) z‖ ≤ A)
    (p e d : Plane × Plane) (T : (Plane × Plane) →L[ℝ] Plane)
    (he : ‖T e‖ ≤ 4) (hd : ‖T d‖ ≤ 4) :
    JetBound ((fun x => (0 : ℝ) - planeBump x) ∘ T) p e d (A * 4 ^ 2) := by
  have hs : ContDiff ℝ ∞ (planeBump : Plane → ℝ) := planeBump.contDiff
  refine cutoff_jet_comp T (contDiff_const.sub hs) ?_ (hjet _).1 (hjet _).2
    (by norm_num) he hd
  simp only [zero_sub, norm_neg, Real.norm_of_nonneg planeBump.nonneg]
  exact planeBump.le_one.trans hA

private lemma innerCut_jet {A R : ℝ} (hA : 1 ≤ A) (hR : 0 < R)
    (hjet : ∀ z : Plane,
      ‖fderiv ℝ (fun x => (1 : ℝ) - planeBump x) z‖ ≤ A ∧
      ‖iteratedFDeriv ℝ 2 (fun x => (1 : ℝ) - planeBump x) z‖ ≤ A)
    (x y a b : Plane) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    let r := ‖x - y‖
    JetBound ((fun x => (1 : ℝ) - planeBump x) ∘ cutDiff R)
      (x,y) (r • (a,0)) (r • (0,b)) (A * 2 ^ 2) := by
  let r := ‖x - y‖
  let T := cutDiff R
  let G : Plane → ℝ := fun x => 1 - planeBump x
  change JetBound (G ∘ T) (x,y) (r • (a,0)) (r • (0,b)) _
  have hr : 0 ≤ r := norm_nonneg _
  by_cases h : R * r ≤ 2
  · have hg : ContDiff ℝ ∞ G := contDiff_const.sub planeBump.contDiff
    have hval : ‖G (T (x,y))‖ ≤ A := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr planeBump.le_one)]
      exact (sub_le_self _ planeBump.nonneg).trans hA
    refine cutoff_jet_comp T hg hval (hjet _).1 (hjet _).2 (by norm_num) ?_ ?_
    · have he : T (a,0) = R • a := by simp [T, cutDiff_apply]
      rw [T.map_smul, he, norm_smul, norm_smul, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg hR.le, ← mul_assoc, mul_comm r R]
      exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (by simpa using h)
    · have hd : T (0,b) = -(R • b) := by simp [T, cutDiff_apply, smul_neg]
      rw [T.map_smul, hd, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg hR.le, ← mul_assoc, mul_comm r R]
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by simpa using h)
  · have h' : 2 < ‖T (x,y)‖ := by
      simpa [T, cutDiff_apply, norm_smul, Real.norm_of_nonneg hR.le, r] using lt_of_not_ge h
    have H : G ∘ T =ᶠ[𝓝 (x,y)] (fun _ => 1) := by
      have hopen : IsOpen {q | 2 < ‖T q‖} := isOpen_lt continuous_const T.continuous.norm
      filter_upwards [hopen.mem_nhds h'] with q hq
      change 2 < ‖T q‖ at hq
      have hz := planeBump.zero_of_le_dist (x := T q)
        (by simpa [dist_zero_right, planeBump] using hq.le)
      simp [G, hz]
    exact (JetBound.const _ _ _ 1 (by simp; nlinarith)).congr H

private def truncatedReal (R s : ℝ) (v : Plane → Plane) (p : Plane × Plane) : ℝ :=
  planeBump (R⁻¹ • p.1) * planeBump (R⁻¹ • p.2) *
    (1 - planeBump (R • (p.1 - p.2))) * kernel s v p.1 p.2

private lemma truncatedReal_mixed_bound (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ x y a b : Plane, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖partialD (a,0) (partialD (0,b) (truncatedReal R s v)) (x,y)‖ ≤
        C * ‖x - y‖ ^ (-(s + 2)) := by
  obtain ⟨A, hA, hjet⟩ := planeBump_jet
  obtain ⟨C, hC, hK⟩ := kernel_jet_bound s hv hL
  let M := 4 * (4 * (4 * (A * 4 ^ 2) * (A * 4 ^ 2)) * (A * 2 ^ 2)) * C
  refine ⟨M, by dsimp [M]; positivity, fun R hR x y a b ha hb => ?_⟩
  let F := truncatedReal R s v
  let r := ‖x - y‖
  have hzero (h : F =ᶠ[𝓝 (x,y)] (fun _ => 0)) :
      ‖partialD (a,0) (partialD (0,b) F) (x,y)‖ ≤ M * r ^ (-(s + 2)) := by
    have h0 : JetBound (fun _ : Plane × Plane => (0 : ℝ)) (x,y) (a,0) (0,b) 0 :=
      JetBound.const _ _ _ _ (by simp)
    exact (h0.congr h).mixed.trans (by dsimp [M]; positivity)
  by_cases hxy : x = y
  · apply hzero
    have hp : cutDiff R (x,y) = 0 := by simp [cutDiff_apply, hxy]
    have he₀ : ∀ᶠ z : Plane in 𝓝 (0 : Plane), planeBump z = 1 :=
      planeBump.eventuallyEq_one
    have he : ∀ᶠ z : Plane in 𝓝 (cutDiff R (x,y)), planeBump z = 1 := by
      simpa only [hp] using he₀
    filter_upwards [(cutDiff R).continuous.continuousAt.eventually he] with q hq
    change planeBump (R • (q.1 - q.2)) = 1 at hq
    simp [F, truncatedReal, hq]
  by_cases hout : r ≤ 4 * R
  · let e : Plane × Plane := r • (a,0)
    let d : Plane × Plane := r • (0,b)
    let T₁ := cutFst R
    let T₂ := cutSnd R
    let T₃ := cutDiff R
    let G : Plane → ℝ := fun z => 0 - planeBump z
    let H : Plane → ℝ := fun z => 1 - planeBump z
    let K : Plane × Plane → ℝ := fun q => kernel s v q.1 q.2
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hscale (z : Plane) (hz : ‖z‖ ≤ 1) : ‖R⁻¹ • (r • z)‖ ≤ 4 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        Real.norm_of_nonneg hr.le]
      have h' : r * ‖z‖ ≤ 4 * R := by
        exact (mul_le_mul_of_nonneg_left hz hr.le).trans (by rwa [mul_one])
      rwa [← div_eq_inv_mul, div_le_iff₀ hR]
    have h₁ : JetBound (G ∘ T₁) (x,y) e d (A * 4 ^ 2) :=
      outerCut_jet hA (hjet 0) _ _ _ T₁ (hscale a ha) (by simp [T₁, cutFst, d])
    have h₂ : JetBound (G ∘ T₂) (x,y) e d (A * 4 ^ 2) :=
      outerCut_jet hA (hjet 0) _ _ _ T₂ (by simp [T₂, cutSnd, e]) (hscale b hb)
    have h₃ : JetBound (H ∘ T₃) (x,y) e d (A * 2 ^ 2) :=
      innerCut_jet hA hR (hjet 1) x y a b ha hb
    have hG : ContDiff ℝ ∞ G := contDiff_const.sub planeBump.contDiff
    have hH : ContDiff ℝ ∞ H := contDiff_const.sub planeBump.contDiff
    have hG₁ : ContDiffAt ℝ ∞ (G ∘ T₁) (x,y) := (hG.comp T₁.contDiff).contDiffAt
    have hG₂ : ContDiffAt ℝ ∞ (G ∘ T₂) (x,y) := (hG.comp T₂.contDiff).contDiffAt
    have hH₃ : ContDiffAt ℝ ∞ (H ∘ T₃) (x,y) := (hH.comp T₃.contDiff).contDiffAt
    have hK' : ContDiffAt ℝ ∞ K (x,y) := contDiffAt_kernel s hv hxy
    have hF : F = fun z => ((G ∘ T₁) z * (G ∘ T₂) z) * (H ∘ T₃) z * K z := by
      funext z
      simp [F, truncatedReal, G, H, T₁, T₂, T₃, K, cutFst, cutSnd, cutDiff_apply]
    have hprod : JetBound F (x,y) e d (M * r ^ (-s)) := by
      have hh := (((h₁.mul hG₁ hG₂ h₂).mul (hG₁.mul hG₂) hH₃ h₃).mul
        ((hG₁.mul hG₂).mul hH₃) hK' (hK x y a b hxy ha hb))
      rw [hF]
      convert hh using 1
      dsimp [M]
      ring
    have hdiff : DifferentiableAt ℝ (partialD (0,b) F) (x,y) := by
      rw [hF]
      exact (partialD_smooth (((hG₁.mul hG₂).mul hH₃).mul hK') (0,b)).differentiableAt
        (by simp)
    have he (q : Plane × Plane) (f : Plane × Plane → ℝ) :
        partialD (r • q) f = fun z => r • partialD q f z :=
      funext fun z => (fderiv ℝ f z).map_smul r q
    have hnorm (u : ℝ) : ‖r • u‖ = r * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hmix := hprod.mixed
    change ‖partialD (r • (a,0)) (partialD (r • (0,b)) F) (x,y)‖ ≤ _ at hmix
    rw [he (0,b), he (a,0), hnorm] at hmix
    rw [partialD_const_smul hdiff, hnorm] at hmix
    change ‖partialD (a,0) (partialD (0,b) F) (x,y)‖ ≤ M * r ^ (-(s + 2))
    apply le_of_mul_le_mul_left _ (mul_pos hr hr)
    have hpow : r * r * (M * r ^ (-(s + 2))) = M * r ^ (-s) := by
      rw [show r * r * (M * r ^ (-(s + 2))) = M * (r ^ (2 : ℕ) * r ^ (-(s + 2))) by ring,
        ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      push_cast
      ring
    rw [hpow, mul_assoc]
    exact hmix
  · have h : 2 * R < ‖x‖ ∨ 2 * R < ‖y‖ := by
      by_contra! hn
      have := norm_sub_le x y
      dsimp [r] at hout
      linarith [lt_of_not_ge hout]
    apply hzero
    have hvanish (z : Plane) (hz : 2 * R < ‖z‖) : planeBump (R⁻¹ • z) = 0 := by
      apply planeBump.zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      change 2 ≤ R⁻¹ * ‖z‖
      rw [← div_eq_inv_mul, le_div_iff₀ hR]
      exact hz.le
    rcases h with hx | hy
    · have hopen : IsOpen {q : Plane × Plane | 2 * R < ‖q.1‖} :=
        isOpen_lt continuous_const continuous_fst.norm
      have hx' : ∀ᶠ q : Plane × Plane in 𝓝 (x,y), 2 * R < ‖q.1‖ :=
        hopen.mem_nhds hx
      filter_upwards [hx'] with q hq
      simp [F, truncatedReal, hvanish _ hq]
    · have hopen : IsOpen {q : Plane × Plane | 2 * R < ‖q.2‖} :=
        isOpen_lt continuous_const continuous_snd.norm
      have hy' : ∀ᶠ q : Plane × Plane in 𝓝 (x,y), 2 * R < ‖q.2‖ :=
        hopen.mem_nhds hy
      filter_upwards [hy'] with q hq
      simp [F, truncatedReal, hvanish _ hq]

private lemma partialD_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (e : E) :
    partialD e (Complex.ofReal ∘ f) = Complex.ofReal ∘ partialD e f := by
  funext p
  change partialD e (Complex.ofRealCLM ∘ f) p = _
  rw [partialD, fderiv_comp p Complex.ofRealCLM.differentiableAt (hf p),
    Complex.ofRealCLM.fderiv]
  rfl

private lemma norm_mixed_directional_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (e d : E × E) (p : E) {C : ℝ}
    (h : ∀ a ∈ ({e.1, e.2} : Set E), ∀ b ∈ ({d.1, d.2} : Set E),
      ‖partialD a (partialD b f) p‖ ≤ C) :
    ‖directional e (directional d f) p‖ ≤ 4 * C := by
  let g := partialD d.1 f
  let k := partialD d.2 f
  have hg : DifferentiableAt ℝ g p := (partialD_smooth hf.contDiffAt _).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k p := (partialD_smooth hf.contDiffAt _).differentiableAt (by simp)
  have hp : directional d f = fun z => g z + Complex.I * k z := rfl
  have hsplit (a : E) : partialD a (directional d f) p =
      partialD a g p + Complex.I * partialD a k p := by
    rw [hp]
    have hki : HasFDerivAt (fun z => Complex.I * k z) (Complex.I • fderiv ℝ k p) p :=
      hk.hasFDerivAt.const_mul Complex.I
    have hsum := hg.hasFDerivAt.add hki
    change HasFDerivAt (fun z => g z + Complex.I * k z) _ p at hsum
    unfold partialD
    rw [hsum.fderiv]
    simp [smul_eq_mul]
  have hA (a : E) (ha : a ∈ ({e.1, e.2} : Set E)) :
      ‖partialD a (directional d f) p‖ ≤ C + C := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    exact add_le_add (h a ha d.1 (by simp)) (h a ha d.2 (by simp))
  change ‖partialD e.1 (directional d f) p +
      Complex.I * partialD e.2 (directional d f) p‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (add_le_add (hA _ (by simp)) (hA _ (by simp))).trans_eq (by ring)

private lemma truncatedKernel_directional_bound (s : ℝ) {v : Plane → Plane} {L : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ p : Plane × Plane,
      ‖directional (liftFst planeDir) (directional (liftSnd planeDir) (truncatedKernel R s v)) p‖ ≤
        C * ‖p.1 - p.2‖ ^ (-(s + 2)) := by
  obtain ⟨C, hC, h⟩ := truncatedReal_mixed_bound s hv hL
  refine ⟨4 * C, by positivity, fun R hR p => ?_⟩
  let K := truncatedKernel R s v
  let F := truncatedReal R s v
  have hKF : K = Complex.ofReal ∘ F := rfl
  have hK : ContDiff ℝ ∞ K := truncatedKernel_smooth R s hv
  have hF : ContDiff ℝ ∞ F := Complex.reCLM.contDiff.comp hK
  have hh (a b : Plane) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖partialD (a,0) (partialD (0,b) K) p‖ ≤ C * ‖p.1 - p.2‖ ^ (-(s + 2)) := by
    have hd : Differentiable ℝ (partialD (0,b) F) := fun _ =>
      (partialD_smooth hF.contDiffAt _).differentiableAt (by simp)
    rw [hKF, partialD_ofReal (hF.differentiable (by simp)), partialD_ofReal hd]
    change ‖(↑(partialD (a,0) (partialD (0,b) F) p) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact h R hR p.1 p.2 a b ha hb
  rw [mul_assoc]
  apply norm_mixed_directional_bound hK
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, liftFst, liftSnd] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> apply hh <;>
    simp [planeDir, EuclideanSpace.norm_single]


private def frequencyRadius (ξ : Plane) : ℝ := 2 * Real.pi * ‖ξ‖

private def freqCut (R : ℝ) (ξ : Plane) : ℝ :=
  planeBump (R⁻¹ • ξ) * (1 - planeBump (R • ξ))

private lemma freqCut_nonneg (R : ℝ) (ξ : Plane) : 0 ≤ freqCut R ξ :=
  mul_nonneg planeBump.nonneg (sub_nonneg.mpr planeBump.le_one)

private lemma freqCut_le_one (R : ℝ) (ξ : Plane) : freqCut R ξ ≤ 1 := by
  unfold freqCut
  simpa only [one_mul] using mul_le_mul planeBump.le_one
    (sub_le_self 1 planeBump.nonneg) (sub_nonneg.mpr planeBump.le_one) zero_le_one

private lemma freqCut_ae_zero (R : ℝ) : freqCut R =ᶠ[𝓝 0] (fun _ => 0) := by
  have he : ∀ᶠ z : Plane in 𝓝 (0 : Plane), planeBump z = 1 := planeBump.eventuallyEq_one
  have ht : Filter.Tendsto (fun z : Plane => R • z) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : Plane => R • z) (0 : Plane) :=
      (show Continuous (fun z : Plane => R • z) by fun_prop).continuousAt
    exact (by simpa only [smul_zero] using hc.tendsto)
  filter_upwards [ht.eventually he] with z hz
  simp [freqCut, hz]

private lemma freqCut_eventually_one {ξ : Plane} (hξ : ξ ≠ 0) :
    ∀ᶠ R : ℝ in Filter.atTop, freqCut R ξ = 1 := by
  have hd : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  filter_upwards [Filter.eventually_ge_atTop (max 1 (max ‖ξ‖ (2 / ‖ξ‖)))] with R hR
  have hpos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hR' : max ‖ξ‖ (2 / ‖ξ‖) ≤ R := (le_max_right _ _).trans hR
  have h : planeBump (R⁻¹ • ξ) = 1 := by
    apply planeBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    change R⁻¹ * ‖ξ‖ ≤ 1
    rw [← div_eq_inv_mul, div_le_one hpos]
    exact (le_max_left _ _).trans hR'
  have h' : planeBump (R • ξ) = 0 := by
    apply planeBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
    change 2 ≤ R * ‖ξ‖
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans hR')
  simp [freqCut, h, h']

private lemma frequencyRadius_pos {ξ : Plane} (hξ : ξ ≠ 0) : 0 < frequencyRadius ξ :=
  mul_pos (by positivity) (norm_pos_iff.mpr hξ)

private lemma planeSymbol_ne_zero {ξ : Plane} (hξ : ξ ≠ 0) : planeSymbol ξ ≠ 0 :=
  norm_pos_iff.mp (by rw [planeSymbol_norm]; exact frequencyRadius_pos hξ)

private def freqPotentialFn (R a : ℝ) (F : 𝓢(Plane, ℂ)) (ξ : Plane) : ℂ :=
  (freqCut R ξ * frequencyRadius ξ ^ a : ℝ) • (F ξ / planeSymbol ξ)

private lemma freqPotentialFn_smooth (R a : ℝ) (F : 𝓢(Plane, ℂ)) :
    ContDiff ℝ ∞ (freqPotentialFn R a F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [freqCut_ae_zero R] with z hz
    change freqCut R z = 0 at hz
    simp [freqPotentialFn, hz]
  have hrad : ContDiffAt ℝ ∞ frequencyRadius ξ :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hξ)
  have hpow := hrad.rpow_const_of_ne (p := a) (frequencyRadius_pos hξ).ne'
  have hb : ContDiff ℝ ∞ (planeBump : Plane → ℝ) := planeBump.contDiff
  have hcut : ContDiff ℝ ∞ (freqCut R) := (hb.comp (by fun_prop)).mul
    (contDiff_const.sub (hb.comp (by fun_prop)))
  have hsym : ContDiff ℝ ∞ planeSymbol := by
    let L (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    unfold planeSymbol
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (L 0).contDiff).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (L 1).contDiff)))
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (planeSymbol ξ) :=
    ContDiffAt.restrict_scalars ℝ (contDiffAt_inv ℂ (planeSymbol_ne_zero hξ))
  rw [show freqPotentialFn R a F =
    (fun z => (freqCut R z * frequencyRadius z ^ a : ℝ) • (F z * (planeSymbol z)⁻¹)) by
      funext z; simp only [freqPotentialFn, div_eq_mul_inv]]
  exact (hcut.contDiffAt.mul hpow).smul
    ((F.smooth ⊤).contDiffAt.mul (hi.comp ξ hsym.contDiffAt))

private lemma freqPotentialFn_support {R a : ℝ} (hR : 0 < R) (F : 𝓢(Plane, ℂ)) :
    HasCompactSupport (freqPotentialFn R a F) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (2 * R))
  intro z hz
  by_contra h
  have hb : planeBump (R⁻¹ • z) = 0 := by
    apply planeBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    change 2 ≤ R⁻¹ * ‖z‖
    rw [← div_eq_inv_mul, le_div_iff₀ hR]
    exact le_of_lt (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using h))
  exact hz (by simp [freqPotentialFn, freqCut, hb])

private def freqPotential (R a : ℝ) (hR : 0 < R) (F : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  (freqPotentialFn_support hR F).toSchwartzMap (freqPotentialFn_smooth R a F)

private lemma freqPotential_apply (R a : ℝ) (hR : 0 < R) (F : 𝓢(Plane, ℂ)) (ξ : Plane) :
    freqPotential R a hR F ξ = freqPotentialFn R a F ξ := rfl

private lemma frequencyDirectional (R a : ℝ) (hR : 0 < R) (F : 𝓢(Plane, ℂ)) :
    directional planeDir ((𝓕⁻ (freqPotential R a hR F) : 𝓢(Plane, ℂ)) : Plane → ℂ) =
      𝓕⁻ (fun ξ : Plane => (freqCut R ξ * frequencyRadius ξ ^ a) • F ξ) := by
  rw [directional_fourierInv]
  congr 1
  funext ξ
  rw [freqPotential_apply]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [freqPotentialFn, freqCut, planeBump.one_of_mem_closedBall (x := (0 : Plane)) (by
      simp [planeBump])]
  · rw [freqPotentialFn, Complex.real_smul]
    calc
      _ = (↑(freqCut R ξ * frequencyRadius ξ ^ a) : ℂ) *
          (planeSymbol ξ * (F ξ / planeSymbol ξ)) := by ring
      _ = _ := by rw [← mul_div_assoc, mul_comm (planeSymbol ξ), mul_div_cancel_right₀ _ (planeSymbol_ne_zero hξ), Complex.real_smul]

private lemma freqPotential_energy (R s : ℝ) (hR : 0 < R) (hs : 0 < s)
    (F : 𝓢(Plane, ℂ)) (ξ : Plane) :
    frequencyRadius ξ ^ s * ‖freqPotential R (1 - s / 2) hR F ξ‖ ^ 2 ≤ ‖F ξ‖ ^ 2 := by
  by_cases hξ : ξ = 0
  · subst ξ
    simp [frequencyRadius, Real.zero_rpow hs.ne']
  have hq := frequencyRadius_pos hξ
  rw [freqPotential_apply, freqPotentialFn, norm_smul, norm_div, planeSymbol_norm]
  change frequencyRadius ξ ^ s *
    (‖freqCut R ξ * frequencyRadius ξ ^ (1 - s / 2)‖ *
      (‖F ξ‖ / frequencyRadius ξ)) ^ 2 ≤ _
  rw [Real.norm_of_nonneg (by positivity [freqCut_nonneg R ξ])]
  have hq' : frequencyRadius ξ ^ (1 - s / 2) / frequencyRadius ξ =
      frequencyRadius ξ ^ (-s / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (frequencyRadius ξ)]
    rw [← Real.rpow_sub hq]
    congr 1
    ring
  rw [show freqCut R ξ * frequencyRadius ξ ^ (1 - s / 2) * (‖F ξ‖ / frequencyRadius ξ) =
      frequencyRadius ξ ^ (1 - s / 2) / frequencyRadius ξ * (freqCut R ξ * ‖F ξ‖) by ring,
    hq', mul_pow, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  rw [show s + (-s / 2) * (↑(2 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero, one_mul]
  exact pow_le_pow_left₀ (mul_nonneg (freqCut_nonneg R ξ) (norm_nonneg (F ξ)))
    (mul_le_of_le_one_left (norm_nonneg (F ξ)) (freqCut_le_one R ξ)) 2

private lemma frequency_weight_integrable {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (F : 𝓢(Plane, ℂ)) :
    Integrable (fun ξ : Plane => frequencyRadius ξ ^ a • F ξ) := by
  have hmeas : Measurable (fun ξ : Plane => frequencyRadius ξ ^ a • F ξ) := by
    have hF := F.continuous
    unfold frequencyRadius
    fun_prop
  refine ((F.integrable.norm).add ((F.integrable_pow_mul volume 1).const_mul (2 * Real.pi))).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have hn : 0 ≤ frequencyRadius ξ := by unfold frequencyRadius; positivity
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
  simp only [Pi.add_apply, pow_one]
  have hq : frequencyRadius ξ ^ a ≤ 1 + frequencyRadius ξ := by
    by_cases h : frequencyRadius ξ ≤ 1
    · exact (Real.rpow_le_one hn h ha.le).trans (le_add_of_nonneg_right hn)
    · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) ha₁
      rw [Real.rpow_one] at h'
      exact h'.trans (le_add_of_nonneg_left zero_le_one)
  simpa only [add_mul, one_mul, frequencyRadius, mul_assoc] using
    mul_le_mul_of_nonneg_right hq (norm_nonneg (F ξ))

private def weightedData (a : ℝ) (F : 𝓢(Plane, ℂ)) (ξ : Plane) : ℂ :=
  frequencyRadius ξ ^ a • F ξ

private def cutWeightedData (R a : ℝ) (F : 𝓢(Plane, ℂ)) (ξ : Plane) : ℂ :=
  freqCut R ξ • weightedData a F ξ

private lemma measurable_weightedData (a : ℝ) (F : 𝓢(Plane, ℂ)) :
    Measurable (weightedData a F) := by
  have hF := F.continuous
  unfold weightedData frequencyRadius
  fun_prop

private lemma continuous_cutWeightedData (R : ℝ) {a : ℝ} (ha : 0 < a) (F : 𝓢(Plane, ℂ)) :
    Continuous (cutWeightedData R a F) := by
  have hm : Continuous (weightedData a F) := by
    have hF := F.continuous
    exact (show Continuous (frequencyRadius) from continuous_const.mul continuous_norm).rpow_const
      (fun _ => Or.inr ha.le) |>.smul hF
  have hb : Continuous (planeBump : Plane → ℝ) := planeBump.continuous
  unfold cutWeightedData freqCut
  fun_prop

private lemma measurable_cutWeightedData (R a : ℝ) (F : 𝓢(Plane, ℂ)) :
    Measurable (cutWeightedData R a F) := by
  have hm := measurable_weightedData a F
  have hb : Continuous (planeBump : Plane → ℝ) := planeBump.continuous
  unfold cutWeightedData freqCut
  fun_prop

private lemma norm_cutWeightedData_le (R a : ℝ) (F : 𝓢(Plane, ℂ)) (ξ : Plane) :
    ‖cutWeightedData R a F ξ‖ ≤ ‖weightedData a F ξ‖ := by
  rw [cutWeightedData, norm_smul, Real.norm_of_nonneg (freqCut_nonneg R ξ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (freqCut_le_one R ξ)

private lemma norm_fourierInv_le (f : Plane → ℂ) (x : Plane) :
    ‖𝓕⁻ f x‖ ≤ ∫ ξ, ‖f ξ‖ := by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [Circle.norm_smul]

private lemma norm_cutWeightedInv_le (R : ℝ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (F : 𝓢(Plane, ℂ)) (x : Plane) :
    ‖𝓕⁻ (cutWeightedData R a F) x‖ ≤ ∫ ξ, ‖weightedData a F ξ‖ := by
  have hi : Integrable (weightedData a F) := frequency_weight_integrable ha ha₁ F
  have hc := hi.norm.mono' ((measurable_cutWeightedData R a F).aestronglyMeasurable)
    (Filter.Eventually.of_forall (norm_cutWeightedData_le R a F))
  exact (norm_fourierInv_le _ x).trans
    (integral_mono hc.norm hi.norm (norm_cutWeightedData_le R a F))

private lemma continuous_fourierInv {f : Plane → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have hm := memLp_one_iff_integrable.mpr hf
  rw [← Real.Lp.fourierTransformInv_toLp hm]
  exact (Real.Lp.fourierTransformInv hm.toLp).continuous

private lemma cutWeightedInv_tendsto {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (F : 𝓢(Plane, ℂ)) (x : Plane) :
    Filter.Tendsto (fun R : ℝ => 𝓕⁻ (cutWeightedData R a F) x) Filter.atTop
      (𝓝 (𝓕⁻ (weightedData a F) x)) := by
  simp_rw [Real.fourierInv_eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖weightedData a F ξ‖)
  · have hχ : Continuous (fun ξ : Plane => 𝐞 ⟪ξ, x⟫) :=
      Real.continuous_fourierChar.comp (((innerSL ℝ).flip x).continuous)
    exact Filter.Eventually.of_forall fun R =>
      (show Continuous (fun ξ => 𝐞 ⟪ξ, x⟫ • cutWeightedData R a F ξ) from
        hχ.smul ((continuous_cutWeightedData R ha F))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun ξ => by
      rw [Circle.norm_smul]
      exact norm_cutWeightedData_le R a F ξ
  · exact (frequency_weight_integrable ha ha₁ F).norm
  · refine Filter.Eventually.of_forall fun ξ => tendsto_const_nhds.congr' ?_
    by_cases hξ : ξ = 0
    · subst ξ
      exact Filter.Eventually.of_forall fun R => by
        simp [cutWeightedData, weightedData, frequencyRadius, Real.zero_rpow ha.ne']
    · filter_upwards [freqCut_eventually_one hξ] with R hR
      simp [cutWeightedData, hR]


private lemma kernel_pair_majorant {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {A : ℝ} (hA : 0 ≤ A)
    (hfb : ∀ x, ‖f x‖ ≤ A) :
    Integrable (fun p : Plane × Plane => ‖p.1 - p.2‖ ^ (-s) * ‖f p.1‖ * ‖g p.2‖) := by
  let μ : Measure Plane := volume
  let R : Plane → ℝ := fun z => ‖z‖ ^ (-(s + 2)) * min 1 (‖z‖ ^ (2 : ℝ))
  have hR : Integrable R μ := radial_min_integrable hs hs₂
  have hR₀ (z : Plane) : 0 ≤ R z := by unfold R; positivity
  have hFar : Integrable (fun p : Plane × Plane => ‖f p.1‖ * ‖g p.2‖) (μ.prod μ) :=
    hf.norm.mul_prod hg.norm
  have hNear : Integrable (fun p : Plane × Plane => R (p.1 - p.2) * A * ‖g p.2‖) (μ.prod μ) :=
    (measurePreserving_sub_prod μ μ).integrable_comp_of_integrable ((hR.mul_const A).mul_prod hg.norm)
  rw [volume_eq_prod]
  refine (hFar.add hNear).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1 + R (p.1 - p.2)) * ‖f p.1‖ * ‖g p.2‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (radial_kernel_le_one_add hs _ (norm_nonneg _)) (norm_nonneg _))
        (norm_nonneg _)
    _ = ‖f p.1‖ * ‖g p.2‖ + R (p.1 - p.2) * ‖f p.1‖ * ‖g p.2‖ := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfb _) (hR₀ _)) (norm_nonneg _)) _

private lemma kernel_pair_integrable {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    {v : Plane → Plane} {L : ℝ≥0} (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v)
    {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {A : ℝ} (hA : 0 ≤ A)
    (hfb : ∀ x, ‖f x‖ ≤ A) :
    Integrable (fun p : Plane × Plane => (kernel s v p.1 p.2 : ℂ) * f p.1 * g p.2) := by
  obtain ⟨C, hC, hk⟩ := kernel_size_bound s hL
  have hm := measurable_kernel s hv
  refine ((kernel_pair_majorant hs hs₂ hf hg hfm hgm hA hfb).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hk p.1 p.2) (norm_nonneg (f p.1))) (norm_nonneg (g p.2))

private lemma truncatedKernel_integral_tendsto {s : ℝ} {v : Plane → Plane}
    {f g : Plane → ℂ} (hf : Measurable f) (hg : Measurable g) (hv : ContDiff ℝ ∞ v)
    (hi : Integrable (fun p : Plane × Plane => (kernel s v p.1 p.2 : ℂ) * f p.1 * g p.2)) :
    Filter.Tendsto
      (fun R : ℝ => ∫ p : Plane × Plane, truncatedKernel R s v p * f p.1 * g p.2)
      Filter.atTop (𝓝 (∫ p : Plane × Plane, (kernel s v p.1 p.2 : ℂ) * f p.1 * g p.2)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : Plane × Plane => ‖(kernel s v p.1 p.2 : ℂ) * f p.1 * g p.2‖)
  · exact Filter.Eventually.of_forall fun R =>
      (((truncatedKernel_smooth R s hv).continuous.measurable.mul
        (hf.comp measurable_fst)).mul (hg.comp measurable_snd)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun p => by
      simp only [norm_mul, Complex.norm_real]
      gcongr
      exact truncatedKernel_norm_le R s v p
  · exact hi.norm
  · refine Filter.Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [truncatedKernel_eventually s v p] with R hR
    rw [hR]

private lemma truncatedKernel_pairing_tendsto {s : ℝ} {v : Plane → Plane}
    (R : ℝ) (hv : ContDiff ℝ ∞ v) {f g : ℝ → Plane → ℂ} {f₀ g₀ : Plane → ℂ}
    {A B : ℝ} (hfm : ∀ i, Measurable (f i)) (hgm : ∀ i, Measurable (g i))
    (hfb : ∀ i x, ‖f i x‖ ≤ A) (hgb : ∀ i x, ‖g i x‖ ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, Filter.Tendsto (fun i => f i x) Filter.atTop (𝓝 (f₀ x)))
    (hg : ∀ x, Filter.Tendsto (fun i => g i x) Filter.atTop (𝓝 (g₀ x)))
    (hR : 0 < R) :
    Filter.Tendsto (fun i => ∫ p : Plane × Plane, truncatedKernel R s v p * f i p.1 * g i p.2)
      Filter.atTop (𝓝 (∫ p : Plane × Plane, truncatedKernel R s v p * f₀ p.1 * g₀ p.2)) := by
  have hm := (truncatedKernel_smooth R s hv).continuous
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : Plane × Plane => ‖truncatedKernel R s v p‖ * A * B)
  · exact Filter.Eventually.of_forall fun i =>
      ((hm.measurable.mul ((hfm i).comp measurable_fst)).mul
        ((hgm i).comp measurable_snd)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun p => by
      simp only [norm_mul]
      gcongr
      · exact hfb i _
      · exact hgb i _
  · exact (((hm.integrable_of_hasCompactSupport (truncatedKernel_compactSupport hR v)).norm).mul_const A).mul_const B
  · exact Filter.Eventually.of_forall fun p => (tendsto_const_nhds.mul (hf p.1)).mul (hg p.2)

private lemma freqPotential_energy_integral {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (F : 𝓢(Plane, ℂ)) :
    let U : 𝓢(Plane, ℂ) := 𝓕⁻ (freqPotential R (1 - s / 2) hR F)
    let E := fun ξ : Plane => (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 U ξ‖ ^ 2
    Integrable E ∧ (∫ ξ, E ξ) ≤ ∫ ξ, ‖F ξ‖ ^ 2 := by
  intro U E
  have hF := (memLp_two_iff_integrable_sq_norm (F.memLp 2).1).1 (F.memLp 2)
  have hU : 𝓕 U = freqPotential R (1 - s / 2) hR F :=
    FourierTransform.fourier_fourierInv_eq _
  have hUb (ξ : Plane) : E ξ ≤ ‖F ξ‖ ^ 2 := by
    simpa only [E, hU, frequencyRadius] using freqPotential_energy R s hR hs F ξ
  have hE₀ (ξ : Plane) : 0 ≤ E ξ := by dsimp [E]; positivity
  have hEm : Measurable E := by
    dsimp only [E]
    have hcont := (𝓕 U : 𝓢(Plane, ℂ)).continuous
    fun_prop
  have hE := hF.mono' hEm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (hE₀ ξ)]
    exact hUb ξ)
  exact ⟨hE, integral_mono hE hF hUb⟩

private lemma truncatedKernel_weighted_bound {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) {C : ℝ} (hC : 0 ≤ C)
    {R : ℝ} (hR : 0 < R)
    (hK : ∀ p : Plane × Plane,
      ‖directional (liftFst planeDir) (directional (liftSnd planeDir) (truncatedKernel R s v)) p‖ ≤
        C * ‖p.1 - p.2‖ ^ (-(s + 2)))
    (F G : 𝓢(Plane, ℂ)) :
    let a := 1 - s / 2
    ‖∫ p : Plane × Plane, truncatedKernel R s v p *
      𝓕⁻ (weightedData a F) p.1 * 𝓕⁻ (weightedData a G) p.2‖ ≤
      C / 2 * Real.sqrt (energyConstant s * ∫ ξ, ‖F ξ‖ ^ 2) *
        Real.sqrt (energyConstant s * ∫ ξ, ‖G ξ‖ ^ 2) := by
  intro a
  have ha : 0 < a := by dsimp [a]; linarith
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  let D (T : 𝓢(Plane, ℂ)) (i : ℝ) := 𝓕⁻ (cutWeightedData i a T)
  let M (T : 𝓢(Plane, ℂ)) := ∫ ξ, ‖weightedData a T ξ‖
  have hM (T : 𝓢(Plane, ℂ)) : 0 ≤ M T := integral_nonneg fun _ => norm_nonneg _
  have hmeas (T : 𝓢(Plane, ℂ)) (i : ℝ) : Measurable (D T i) :=
    (continuous_fourierInv ((frequency_weight_integrable ha ha₁ T).norm.mono'
      (measurable_cutWeightedData i a T).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_cutWeightedData_le i a T)))).measurable
  have hh := (truncatedKernel_pairing_tendsto (s := s) R hv
    (hmeas F) (hmeas G) (fun i x => norm_cutWeightedInv_le i ha ha₁ F x)
    (fun i x => norm_cutWeightedInv_le i ha ha₁ G x) (hM F) (hM G)
    (cutWeightedInv_tendsto ha ha₁ F) (cutWeightedInv_tendsto ha ha₁ G) hR).norm
  apply le_of_tendsto hh
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with i hi
  let U : 𝓢(Plane, ℂ) := 𝓕⁻ (freqPotential i a hi F)
  let W : 𝓢(Plane, ℂ) := 𝓕⁻ (freqPotential i a hi G)
  have hD (T : 𝓢(Plane, ℂ)) :
      directional planeDir ((𝓕⁻ (freqPotential i a hi T) : 𝓢(Plane, ℂ)) : Plane → ℂ) = D T i := by
    rw [frequencyDirectional]
    congr 1
    funext ξ
    exact mul_smul _ _ _
  obtain ⟨hF, hFb⟩ := freqPotential_energy_integral hi hs F
  obtain ⟨hG, hGb⟩ := freqPotential_energy_integral hi hs G
  change ‖∫ p : Plane × Plane, truncatedKernel R s v p * D F i p.1 * D G i p.2‖ ≤ _
  rw [← hD F, ← hD G]
  refine (compact_kernel_schwartz_bound hs hs₂ (truncatedKernel R s v) U W
    (truncatedKernel_smooth R s hv) (truncatedKernel_compactSupport hR v)
    (truncatedKernel_symm R s v) hC (Filter.Eventually.of_forall hK) hF hG).trans ?_
  have heC := energyConstant_nonneg s
  gcongr

private lemma kernel_weighted_bound {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    {v : Plane → Plane} {L : ℝ≥0} (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : 𝓢(Plane, ℂ),
      let a := 1 - s / 2
      let f := 𝓕⁻ (weightedData a F)
      let g := 𝓕⁻ (weightedData a G)
      Integrable f → Integrable g →
      ‖∫ p : Plane × Plane, (kernel s v p.1 p.2 : ℂ) * f p.1 * g p.2‖ ≤
        C / 2 * Real.sqrt (energyConstant s * ∫ ξ, ‖F ξ‖ ^ 2) *
          Real.sqrt (energyConstant s * ∫ ξ, ‖G ξ‖ ^ 2) := by
  obtain ⟨C, hC, hK⟩ := truncatedKernel_directional_bound s hv hL
  refine ⟨C, hC, ?_⟩
  intro F G a f g hf hg
  have ha : 0 < a := by dsimp [a]; linarith
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have hfm : Measurable f := (continuous_fourierInv (frequency_weight_integrable ha ha₁ F)).measurable
  have hgm : Measurable g := (continuous_fourierInv (frequency_weight_integrable ha ha₁ G)).measurable
  have hI := kernel_pair_integrable hs hs₂ hv hL hf hg hfm hgm
    (integral_nonneg fun ξ => norm_nonneg (weightedData a F ξ))
    (norm_fourierInv_le (weightedData a F))
  apply le_of_tendsto (truncatedKernel_integral_tendsto hfm hgm hv hI).norm
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  exact truncatedKernel_weighted_bound hs hs₂ hv hC hR (hK R hR) F G

private def phaseWeight (a : ℝ) (z ξ : Plane) : ℝ :=
  ‖z‖ ^ (-(a + 2)) * ‖phase z ξ - 1‖ ^ 2

private def phaseConstant (a : ℝ) : ℝ :=
  (∫ z : Plane, phaseWeight a z planeDir.1) / (2 * Real.pi) ^ a

private lemma norm_planeDir_fst : ‖planeDir.1‖ = 1 := by
  simp [planeDir, PiLp.norm_single]

private lemma integral_phaseWeight {a : ℝ} (ha : 0 < a) (ξ : Plane) :
    (∫ z : Plane, phaseWeight a z ξ) = phaseConstant a * frequencyRadius ξ ^ a := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [phaseWeight, phase, frequencyRadius, Real.zero_rpow ha.ne']
  let q := ‖ξ‖
  have hq : 0 < q := norm_pos_iff.mpr hξ
  let e := planeDir.1
  let ξ₀ := q⁻¹ • ξ
  have hn : ‖ξ₀‖ = ‖e‖ := by
    rw [norm_planeDir_fst, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    exact inv_mul_cancel₀ hq.ne'
  let T := (ℝ ∙ (ξ₀ - e))ᗮ.reflection
  have hT : T ξ₀ = e := Submodule.reflection_sub hn
  have hTξ : T ξ = q • e := by
    rw [← hT, ← T.map_smul, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  have hphase (z : Plane) : phase z ξ = phase (q • T z) e := by
    unfold phase
    have hh : ⟪z, ξ⟫ = ⟪q • T z, e⟫ := by
      rw [real_inner_smul_left, ← T.inner_map_map z ξ, hTξ, real_inner_smul_right]
    rw [hh]
  let F : Plane → ℝ := fun z => phaseWeight a z e
  have hscale (z : Plane) : phaseWeight a z ξ = q ^ (a + 2) * F (q • T z) := by
    dsimp [F, phaseWeight]
    rw [hphase, norm_smul, Real.norm_of_nonneg hq.le, T.norm_map, ← mul_assoc,
      Real.mul_rpow hq.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hq,
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hpres : MeasurePreserving T (volume : Measure Plane) volume := T.measurePreserving
  simp_rw [hscale]
  rw [integral_const_mul,
    MeasurePreserving.integral_comp hpres T.toHomeomorph.measurableEmbedding (fun z => F (q • z)),
    integral_comp_smul_of_nonneg volume F q (hR := hq.le)]
  simp only [smul_eq_mul, finrank_euclideanSpace_fin]
  rw [← mul_assoc, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq.le, ← Real.rpow_add hq,
    show a + 2 + -((2 : ℕ) : ℝ) = a by push_cast; ring]
  unfold phaseConstant frequencyRadius
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hq.le]
  change q ^ a * (∫ z, F z) =
    (∫ z, F z) / (2 * Real.pi) ^ a * ((2 * Real.pi) ^ a * q ^ a)
  field_simp [show (2 * Real.pi) ^ a ≠ 0 by positivity]

private lemma phaseConstant_pos {a : ℝ} (ha : 0 < a) (ha₂ : a < 2) :
    0 < phaseConstant a := by
  unfold phaseConstant
  apply div_pos _ (by positivity)
  have hi : Integrable (fun z => phaseWeight a z planeDir.1) := (phase_energy ha ha₂ _).1
  rw [integral_pos_iff_support_of_nonneg (fun z => by dsimp [phaseWeight]; positivity) hi]
  let x := (1 / 2 : ℝ) • planeDir.1
  have hx : ‖x‖ = 1 / 2 := by simp [x, norm_smul, norm_planeDir_fst, abs_of_nonneg]
  have hx₀ : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; norm_num at hx
  have hphase : phase x planeDir.1 = -1 := by
    unfold phase
    rw [show x = (1 / 2 : ℝ) • planeDir.1 from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_planeDir_fst]
    norm_num only [one_pow, mul_one]
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, mul_comm,
      Complex.exp_pi_mul_I]
  have hcont : ContinuousAt (fun z => phaseWeight a z planeDir.1) x := by
    dsimp [phaseWeight, phase]
    exact (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))).mul
      (by fun_prop)
  have hpos : 0 < phaseWeight a x planeDir.1 := by
    rw [phaseWeight, hx, hphase]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos (by norm_num) _)
  apply measure_pos_of_mem_nhds volume (x := x)
  filter_upwards [hcont.eventually (IsOpen.mem_nhds isOpen_Ioi hpos)] with z hz
  exact ne_of_gt hz

private lemma phase_norm_sq (z ξ : Plane) :
    (↑(‖phase z ξ - 1‖ ^ 2) : ℂ) = 2 - phase z ξ - phase (-z) ξ := by
  have hc : star (phase z ξ) = phase (-z) ξ := by
    simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]
  have hn : ‖phase z ξ‖ = 1 := by
    exact Complex.norm_exp_I_mul_ofReal _
  have hm := Complex.mul_conj' (phase z ξ)
  have hm' := Complex.mul_conj' (phase z ξ - 1)
  rw [← Complex.star_def, hc, hn] at hm
  rw [← Complex.star_def, star_sub, star_one, hc] at hm'
  push_cast
  rw [← hm']
  push_cast at hm
  linear_combination hm

private lemma integral_schwartz_difference_bound (u : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Plane,
      (∫ x : Plane, ‖u (x + z) - u x‖) ≤ C * min 1 ‖z‖ := by
  let A := SchwartzMap.seminorm ℝ 0 1 u
  let B := SchwartzMap.seminorm ℝ 3 1 u
  let W : Plane → ℝ := fun x => (1 + ‖x‖) ^ (-(3 : ℝ))
  have hW : Integrable W := integrable_one_add_norm (by norm_num [finrank_euclideanSpace_fin])
  have hW₀ (x : Plane) : 0 ≤ W x := Real.rpow_nonneg (by positivity) _
  let C := 27 * (A + B) * ∫ x, W x
  let D := 2 * ∫ x, ‖u x‖
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg hW₀)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C + D, add_nonneg hC hD, fun z => ?_⟩
  have hu : Integrable (u : Plane → ℂ) := u.integrable
  have hd : Integrable (fun x => ‖u (x + z) - u x‖) := ((hu.comp_add_right z).sub hu).norm
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right hz]
    have hb (x p : Plane) (hp : p ∈ Metric.closedBall x 1) :
        ‖fderiv ℝ u p‖ ≤ 27 * (A + B) * W x := by
      have hpx : ‖x‖ ≤ ‖p‖ + 1 := by
        have h := Metric.mem_closedBall.mp hp
        rw [dist_eq_norm] at h
        rw [norm_sub_rev] at h
        linarith [norm_sub_norm_le x p]
      have h0 : ‖fderiv ℝ u p‖ ≤ A := by
        simpa [A, norm_iteratedFDeriv_one] using u.norm_iteratedFDeriv_le_seminorm ℝ 1 p
      have h3 : ‖p‖ ^ 3 * ‖fderiv ℝ u p‖ ≤ B := by
        simpa [B, norm_iteratedFDeriv_one] using u.le_seminorm ℝ 3 1 p
      unfold W
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      by_cases hp₁ : ‖p‖ ≤ 1
      · calc
          _ ≤ A * 3 ^ (3 : ℕ) := by gcongr <;> linarith
          _ ≤ _ := by nlinarith
      · calc
          _ ≤ ‖fderiv ℝ u p‖ * (3 * ‖p‖) ^ 3 := by gcongr <;> linarith
          _ = 27 * (‖p‖ ^ 3 * ‖fderiv ℝ u p‖) := by ring
          _ ≤ _ := by linarith
    have hl (x : Plane) : ‖u (x + z) - u x‖ ≤ 27 * (A + B) * W x * ‖z‖ := by
      have huv : Differentiable ℝ (u : Plane → ℂ) := (u.smooth ⊤).differentiable (by simp)
      have hzx : x + z ∈ Metric.closedBall x 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      simpa only [add_sub_cancel_left] using
        (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
          (fun p _ => huv p) (hb x) (Metric.mem_closedBall_self (by norm_num)) hzx
    calc
      _ ≤ ∫ x, 27 * (A + B) * W x * ‖z‖ :=
        integral_mono hd ((hW.const_mul _).mul_const _) hl
      _ = C * ‖z‖ := by rw [integral_mul_const, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (norm_nonneg _)
  · rw [min_eq_left (le_of_not_ge hz), mul_one]
    calc
      _ ≤ ∫ x, ‖u (x + z)‖ + ‖u x‖ :=
        integral_mono hd ((hu.norm.comp_add_right z).add hu.norm) (fun x => norm_sub_le _ _)
      _ = D := by
        rw [integral_add (hu.norm.comp_add_right z) hu.norm,
          integral_add_right_eq_self (fun x : Plane => ‖u x‖) z]
        ring
      _ ≤ _ := le_add_of_nonneg_left hC

private lemma schwartz_difference_integrable {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (u : 𝓢(Plane, ℂ)) (ε : ℝ) (hε : ‖ε‖ = 1) :
    Integrable (fun p : Plane × Plane => ‖p.1‖ ^ (-(a + 2)) • (u (p.2 + ε • p.1) - u p.2))
      ((volume : Measure Plane).prod volume) := by
  let T : Plane × Plane → ℂ := fun p => ‖p.1‖ ^ (-(a + 2)) • (u (p.2 + ε • p.1) - u p.2)
  have hu := u.continuous
  have hm : AEStronglyMeasurable T ((volume : Measure Plane).prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold T
    fun_prop
  obtain ⟨C, hC, h⟩ := integral_schwartz_difference_bound u
  apply (integrable_prod_iff hm).2
  refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
  · have huI : Integrable (u : Plane → ℂ) := u.integrable
    exact ((huI.comp_add_right (ε • z)).sub huI).smul (‖z‖ ^ (-(a + 2)))
  have hR := (radial_min_integrable ha ha₁).const_mul C
  refine hR.mono' hm.norm.integral_prod_right' (Filter.Eventually.of_forall fun z => ?_)
  have hn : ∀ x, ‖T (z, x)‖ = ‖z‖ ^ (-(a + 2)) * ‖u (x + ε • z) - u x‖ := fun x => by
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [hn, integral_const_mul]
  have hz := h (ε • z)
  rw [norm_smul, hε, one_mul] at hz
  have hb := mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (norm_nonneg z) (-(a + 2)))
  rw [Real.rpow_one, ← mul_assoc, mul_comm C]
  exact hb.trans_eq (mul_assoc _ _ _).symm

private def schwartzHomogeneous (a : ℝ) (u : 𝓢(Plane, ℂ)) : Plane → ℂ :=
  𝓕⁻ (weightedData a (𝓕 u))

set_option maxHeartbeats 700000 in
private lemma schwartzHomogeneous_difference {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (u : 𝓢(Plane, ℂ)) (x : Plane) :
    (∫ z : Plane, ‖z‖ ^ (-(a + 2)) • (-(u (x + z) - u x) - (u (x - z) - u x))) =
      phaseConstant a • schwartzHomogeneous a u x := by
  let V (z : Plane) : 𝓢(Plane, ℂ) := u.compSubConstCLM ℂ (-z) - u
  let W (z : Plane) : 𝓢(Plane, ℂ) := -(V z + V (-z))
  let F : 𝓢(Plane, ℂ) := 𝓕 u
  have hW (z ξ : Plane) : (𝓕 (W z)) ξ = (‖phase z ξ - 1‖ ^ 2 : ℝ) • F ξ := by
    change (FourierTransform.fourierₗ ℂ 𝓢(Plane, ℂ) (-(V z + V (-z)))) ξ = _
    rw [map_neg, map_add]
    change (-(𝓕 (V z) + 𝓕 (V (-z))) : 𝓢(Plane, ℂ)) ξ = _
    simp only [SchwartzMap.neg_apply, SchwartzMap.add_apply, V, phase_factor, F,
      Complex.real_smul, phase_norm_sq]
    ring
  let χ (ξ : Plane) : ℂ := Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I)
  have hχ : Continuous χ := by unfold χ; fun_prop
  have hχn (ξ : Plane) : ‖χ ξ‖ = 1 := by
    unfold χ
    rw [mul_comm]
    exact Complex.norm_exp_I_mul_ofReal _
  have hWi (z : Plane) :
      W z x = ∫ ξ : Plane, χ ξ * ((‖phase z ξ - 1‖ ^ 2 : ℝ) • F ξ) := by
    calc
      _ = (𝓕⁻ (𝓕 (W z)) : 𝓢(Plane, ℂ)) x := by rw [FourierTransform.fourierInv_fourier_eq]
      _ = _ := by rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']; simp_rw [hW, χ, smul_eq_mul]
  let H : Plane × Plane → ℂ := fun p => phaseWeight a p.1 p.2 • (χ p.2 * F p.2)
  have hFm := F.continuous
  have hHm : AEStronglyMeasurable H ((volume : Measure Plane).prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold H phaseWeight phase
    fun_prop
  have hH (z ξ : Plane) : ‖H (z, ξ)‖ = phaseWeight a z ξ * ‖F ξ‖ := by
    dsimp only [H]
    rw [norm_smul, norm_mul, hχn, one_mul, Real.norm_of_nonneg (by unfold phaseWeight; positivity)]
  have ha₂ : a < 2 := by linarith
  have hHi : Integrable H ((volume : Measure Plane).prod volume) := by
    apply (integrable_prod_iff' hHm).2
    refine ⟨Filter.Eventually.of_forall fun ξ => ?_, ?_⟩
    · have hz : Integrable (fun z : Plane => phaseWeight a z ξ) := (phase_energy ha ha₂ ξ).1
      exact hz.smul_const (χ ξ * F ξ)
    have hdom := ((frequency_weight_integrable ha ha₁ F).norm).const_mul (energyConstant a)
    refine hdom.mono' hHm.norm.prod_swap.integral_prod_right' (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [hH, integral_mul_const]
    have hle := mul_le_mul_of_nonneg_right (phase_energy ha ha₂ ξ).2 (norm_nonneg (F ξ))
    change _ ≤ energyConstant a * ‖weightedData a F ξ‖
    have hn : 0 ≤ frequencyRadius ξ := by unfold frequencyRadius; positivity
    rw [weightedData, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    exact hle.trans_eq (mul_assoc _ _ _)
  have h1 (z : Plane) : ‖z‖ ^ (-(a + 2)) • (-(u (x + z) - u x) - (u (x - z) - u x)) =
      ∫ ξ : Plane, H (z, ξ) := by
    have hWval : -(u (x + z) - u x) - (u (x - z) - u x) = W z x := by
      simp only [W, V, SchwartzMap.neg_apply, SchwartzMap.add_apply, SchwartzMap.sub_apply,
        SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, neg_neg]
      ring
    rw [hWval, hWi, ← integral_smul]
    congr 1
    funext ξ
    change _ = _
    simp only [H, phaseWeight, Complex.real_smul, Complex.ofReal_mul]
    ring
  have h2 (ξ : Plane) : (∫ z : Plane, H (z, ξ)) =
      phaseConstant a • (χ ξ * weightedData a F ξ) := by
    change (∫ z : Plane, phaseWeight a z ξ • (χ ξ * F ξ)) = _
    rw [integral_smul_const, integral_phaseWeight ha, mul_smul]
    simp only [weightedData, Complex.real_smul]
    ring
  simp_rw [h1]
  rw [← integral_prod _ hHi, integral_prod_symm _ hHi]
  simp_rw [h2, integral_smul, schwartzHomogeneous, Real.fourierInv_eq', smul_eq_mul, χ, F]

private lemma schwartzHomogeneous_integrable {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (u : 𝓢(Plane, ℂ)) :
    Integrable (schwartzHomogeneous a u) := by
  have hpos := phaseConstant_pos ha (by linarith : a < 2)
  have hPos := schwartz_difference_integrable ha ha₁ u 1 (by norm_num)
  have hNeg := schwartz_difference_integrable ha ha₁ u (-1) (by norm_num)
  let T : Plane × Plane → ℂ := fun p => ‖p.1‖ ^ (-(a + 2)) •
    (-(u (p.2 + p.1) - u p.2) - (u (p.2 - p.1) - u p.2))
  have hT : Integrable T ((volume : Measure Plane).prod volume) := by
    convert hPos.neg.sub hNeg using 1
    funext p
    simp only [T, Pi.sub_apply, Pi.neg_apply, smul_add, smul_sub, smul_neg, one_smul, neg_one_smul, sub_eq_add_neg]
  have hi := hT.integral_prod_right
  simp only [T, schwartzHomogeneous_difference ha ha₁.le] at hi
  have hi' := hi.smul ((phaseConstant a)⁻¹)
  convert hi' using 1
  funext x
  simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

open scoped InnerProductSpace

private lemma bounded_pairing_extension
    {P : Type*} [AddCommGroup P] [Module ℂ P] (e : P →ₗ[ℂ] L2) (he : DenseRange e)
    (Q : P →ₗ⋆[ℂ] P →ₗ[ℂ] ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hQ : ∀ f g, ‖Q f g‖ ≤ C * ‖e f‖ * ‖e g‖) :
    ∃ B : L2 →L[ℂ] L2, ∀ f g, ⟪B (e f), e g⟫_ℂ = Q f g := by
  let S (f : P) : StrongDual ℂ L2 := (Q f).extendOfNorm e
  have hS (f g : P) : S f (e g) = Q f g :=
    LinearMap.extendOfNorm_eq he ⟨C * ‖e f‖, hQ f⟩ g
  have hSn (f : P) : ‖S f‖ ≤ C * ‖e f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    exact LinearMap.norm_extendOfNorm_apply_le he _ (hQ f)
  have hSext (A B : StrongDual ℂ L2) (h : ∀ g, A (e g) = B (e g)) : A = B :=
    DFunLike.ext' (he.equalizer A.continuous B.continuous (funext h))
  let Sₗ : P →ₗ⋆[ℂ] StrongDual ℂ L2 :=
    { toFun := S
      map_add' := fun f g => hSext _ _ fun x => by
        simp only [ContinuousLinearMap.add_apply, hS, map_add, LinearMap.add_apply]
      map_smul' := fun c f => hSext _ _ fun x => by
        simp only [ContinuousLinearMap.smul_apply, hS, map_smulₛₗ, LinearMap.smul_apply] }
  let S' := Sₗ.extendOfNorm e
  let B : L2 →L[ℂ] L2 := (InnerProductSpace.toDual ℂ L2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S'
  refine ⟨B, fun f g => ?_⟩
  change ⟪(InnerProductSpace.toDual ℂ L2).symm (S' (e f)), e g⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply,
    LinearMap.extendOfNorm_eq he ⟨C, hSn⟩ f]
  exact hS f g

private def schwartzConj (u : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  u.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private lemma schwartzConj_apply (u : 𝓢(Plane, ℂ)) (x : Plane) :
    schwartzConj u x = star (u x) := rfl

private lemma schwartzHomogeneous_conj {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (u : 𝓢(Plane, ℂ)) (x : Plane) :
    schwartzHomogeneous a (schwartzConj u) x = star (schwartzHomogeneous a u x) := by
  apply (smul_right_injective ℂ (phaseConstant_pos ha (by linarith : a < 2)).ne')
  change phaseConstant a • schwartzHomogeneous a (schwartzConj u) x =
    phaseConstant a • star (schwartzHomogeneous a u x)
  rw [← schwartzHomogeneous_difference ha ha₁]
  have hs (r : ℝ) (z : ℂ) : star (r • z) = r • star z := by simp [Complex.real_smul]
  rw [← hs, ← schwartzHomogeneous_difference ha ha₁]
  simp only [schwartzConj_apply]
  simp only [← star_sub, ← star_neg, ← hs]
  simp only [Complex.star_def, integral_conj]

private lemma schwartzHomogeneous_continuous {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (u : 𝓢(Plane, ℂ)) : Continuous (schwartzHomogeneous a u) :=
  continuous_fourierInv (frequency_weight_integrable ha ha₁ _)

private lemma schwartzHomogeneous_linear {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ H : 𝓢(Plane, ℂ) →ₗ[ℂ] (Plane → ℂ), ∀ u, H u = schwartzHomogeneous a u := by
  have hi (u : 𝓢(Plane, ℂ)) (x : Plane) : Integrable (fun ξ : Plane =>
      Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) * weightedData a (𝓕 u) ξ) := by
    have hm := measurable_weightedData a (𝓕 u)
    refine (frequency_weight_integrable ha ha₁ (𝓕 u)).norm.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_rfl
  refine ⟨{ toFun := schwartzHomogeneous a, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro u w
    funext x
    change schwartzHomogeneous a (u + w) x =
      schwartzHomogeneous a u x + schwartzHomogeneous a w x
    simp only [schwartzHomogeneous, Real.fourierInv_eq', smul_eq_mul]
    rw [← integral_add (hi u x) (hi w x)]
    congr 1
    funext ξ
    have h : 𝓕 (u + w) = 𝓕 u + 𝓕 w :=
      (FourierTransform.fourierₗ ℂ 𝓢(Plane, ℂ)).map_add _ _
    rw [h]
    simp only [weightedData, SchwartzMap.add_apply, smul_add, mul_add]
  · intro c u
    funext x
    change schwartzHomogeneous a (c • u) x = c * schwartzHomogeneous a u x
    simp only [schwartzHomogeneous, Real.fourierInv_eq', smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext ξ
    have h : 𝓕 (c • u) = c • 𝓕 u :=
      (FourierTransform.fourierₗ ℂ 𝓢(Plane, ℂ)).map_smul _ _
    rw [h]
    simp only [weightedData, SchwartzMap.smul_apply, Complex.real_smul, smul_eq_mul]
    ring

private def schwartzL2 : 𝓢(Plane, ℂ) →ₗ[ℂ] L2 :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

private lemma schwartzL2_norm (u : 𝓢(Plane, ℂ)) :
    ‖schwartzL2 u‖ = Real.sqrt (∫ x : Plane, ‖u x‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (schwartzL2 u)), norm_sq_eq_re_inner (𝕜 := ℂ)]
  congr 1
  rw [MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
  apply integral_congr_ae
  have h : schwartzL2 u =ᵐ[volume] (u : Plane → ℂ) := (u.memLp 2).coeFn_toLp
  filter_upwards [h] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma schwartz_test (f : Test) :
    ∃ u : 𝓢(Plane, ℂ), (u : Plane → ℂ) = f ∧ schwartzL2 u = testToL2 f := by
  let u := f.hasCompactSupport.toSchwartzMap f.contDiff
  refine ⟨u, rfl, ?_⟩
  apply Lp.ext
  exact ((u.memLp 2).coeFn_toLp).trans
    (MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)).symm

private lemma integral_schwartzConj_fourier (u : 𝓢(Plane, ℂ)) :
    (∫ ξ : Plane, ‖𝓕 (schwartzConj u) ξ‖ ^ 2) = ∫ ξ : Plane, ‖u ξ‖ ^ 2 := by
  rw [SchwartzMap.integral_norm_sq_fourier]
  simp only [schwartzConj_apply, norm_star]

private lemma schwartz_kernel_pairing {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    {v : Plane → Plane} {L : ℝ≥0} (hv : ContDiff ℝ ∞ v) (hL : LipschitzWith L v) :
    ∃ B : L2 →L[ℂ] L2, ∀ u w : 𝓢(Plane, ℂ),
      ⟪B (schwartzL2 u), schwartzL2 w⟫_ℂ =
        ∫ p : Plane × Plane, (kernel s v p.1 p.2 : ℂ) *
          star (schwartzHomogeneous (1 - s / 2) u p.1) * schwartzHomogeneous (1 - s / 2) w p.2 := by
  let a := 1 - s / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  obtain ⟨C, hC, hb⟩ := kernel_weighted_bound hs hs₂ hv hL
  obtain ⟨H, hH⟩ := schwartzHomogeneous_linear ha ha₁.le
  let F (u w : 𝓢(Plane, ℂ)) : Plane × Plane → ℂ := fun p =>
    (kernel s v p.1 p.2 : ℂ) * star (H u p.1) * H w p.2
  have hi (u w : 𝓢(Plane, ℂ)) : Integrable (F u w) := by
    simp only [F, hH, ← schwartzHomogeneous_conj ha ha₁.le]
    exact kernel_pair_integrable hs hs₂ hv hL
      (schwartzHomogeneous_integrable ha ha₁ (schwartzConj u))
      (schwartzHomogeneous_integrable ha ha₁ w)
      (schwartzHomogeneous_continuous ha ha₁.le (schwartzConj u)).measurable
      (schwartzHomogeneous_continuous ha ha₁.le w).measurable
      (integral_nonneg fun _ => norm_nonneg _) (norm_fourierInv_le _)
  let Q (u : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∫ p, F u w p
      map_add' := fun w₁ w₂ => by
        simp only [F, map_add, Pi.add_apply, mul_add]
        exact integral_add (hi u w₁) (hi u w₂)
      map_smul' := fun c w => by
        simp only [F, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext p
        ring }
  let Qₗ : 𝓢(Plane, ℂ) →ₗ⋆[ℂ] 𝓢(Plane, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := Q
      map_add' := fun u₁ u₂ => by
        ext w
        change (∫ p, F (u₁ + u₂) w p) = (∫ p, F u₁ w p) + ∫ p, F u₂ w p
        rw [← integral_add (hi u₁ w) (hi u₂ w)]
        congr 1
        funext p
        simp [F, map_add, mul_add, add_mul]
      map_smul' := fun c u => by
        ext w
        change (∫ p, F (c • u) w p) = star c * ∫ p, F u w p
        rw [← integral_const_mul]
        congr 1
        funext p
        simp only [F, map_smul, Pi.smul_apply, smul_eq_mul, star_mul]
        ring }
  have he : DenseRange schwartzL2 := SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure Plane)) (by norm_num)
  have heC := energyConstant_nonneg s
  have hQ (u w : 𝓢(Plane, ℂ)) : ‖Qₗ u w‖ ≤
      C / 2 * energyConstant s * ‖schwartzL2 u‖ * ‖schwartzL2 w‖ := by
    change ‖∫ p, F u w p‖ ≤ _
    simp only [F, hH, ← schwartzHomogeneous_conj ha ha₁.le]
    have h := hb (𝓕 (schwartzConj u)) (𝓕 w)
      (schwartzHomogeneous_integrable ha ha₁ (schwartzConj u))
      (schwartzHomogeneous_integrable ha ha₁ w)
    refine h.trans_eq ?_
    rw [integral_schwartzConj_fourier, SchwartzMap.integral_norm_sq_fourier,
      Real.sqrt_mul heC, Real.sqrt_mul heC, ← schwartzL2_norm, ← schwartzL2_norm]
    calc
      _ = C / 2 * (Real.sqrt (energyConstant s) * Real.sqrt (energyConstant s)) *
          ‖schwartzL2 u‖ * ‖schwartzL2 w‖ := by ring
      _ = _ := by rw [Real.mul_self_sqrt heC]
  obtain ⟨B, hB⟩ := bounded_pairing_extension schwartzL2 he Qₗ
    (C / 2 * energyConstant s) (by positivity) hQ
  exact ⟨B, fun u w => by simpa only [Qₗ, Q, LinearMap.coe_mk, AddHom.coe_mk, F, hH] using hB u w⟩

theorem OMA.mo382656_root : type_of% @OMA.S_mo_382656.main := by
  intro s hs hs₂ v hv hvL
  obtain ⟨L, hL⟩ := hvL
  obtain ⟨B, hB⟩ := schwartz_kernel_pairing hs hs₂ hv hL
  refine ⟨B, fun f g => ?_⟩
  obtain ⟨u, hu, huL⟩ := schwartz_test f
  obtain ⟨w, hw, hwL⟩ := schwartz_test g
  let a := 1 - s / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have huD : schwartzHomogeneous a u = homogeneousDerivative a f := by
    unfold schwartzHomogeneous homogeneousDerivative
    congr 1
    funext ξ
    change frequencyRadius ξ ^ a • ((𝓕 u : 𝓢(Plane, ℂ)) : Plane → ℂ) ξ =
      (2 * Real.pi * ‖ξ‖) ^ a • 𝓕 (f : Plane → ℂ) ξ
    rw [SchwartzMap.fourier_coe, hu] <;> rfl
  have hwD : schwartzHomogeneous a w = homogeneousDerivative a g := by
    unfold schwartzHomogeneous homogeneousDerivative
    congr 1
    funext ξ
    change frequencyRadius ξ ^ a • ((𝓕 w : 𝓢(Plane, ℂ)) : Plane → ℂ) ξ =
      (2 * Real.pi * ‖ξ‖) ^ a • 𝓕 (g : Plane → ℂ) ξ
    rw [SchwartzMap.fourier_coe, hw] <;> rfl
  calc
    _ = ⟪schwartzL2 w, B (schwartzL2 u)⟫_ℂ := by
      rw [huL, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(w.memLp 2).coeFn_toLp] with x hx
      change (schwartzL2 w) x = w x at hx
      change star (g x) * B (testToL2 f) x =
        B (testToL2 f) x * star ((schwartzL2 w) x)
      rw [hx, congrFun hw x, mul_comm]
    _ = star (⟪B (schwartzL2 u), schwartzL2 w⟫_ℂ) := (inner_conj_symm _ _).symm
    _ = _ := by
      rw [hB]
      simp only [Complex.star_def, ← integral_conj, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      let K : Plane × Plane → ℂ := fun p => (kernel s v p.1 p.2 : ℂ) *
        schwartzHomogeneous a u p.1 * schwartzHomogeneous a (schwartzConj w) p.2
      have hK : Integrable K :=
        kernel_pair_integrable hs hs₂ hv hL (schwartzHomogeneous_integrable ha ha₁ u)
          (schwartzHomogeneous_integrable ha ha₁ (schwartzConj w))
          (schwartzHomogeneous_continuous ha ha₁.le u).measurable
          (schwartzHomogeneous_continuous ha ha₁.le (schwartzConj w)).measurable
          (integral_nonneg fun _ => norm_nonneg _) (norm_fourierInv_le _)
      have heq : (∫ p, K p) = ∫ p : Plane × Plane, (kernel s v p.1 p.2 : ℂ) *
          schwartzHomogeneous a u p.1 * (starRingEnd ℂ) (schwartzHomogeneous a w p.2) := by
        simp only [K, schwartzHomogeneous_conj ha ha₁.le, Complex.star_def]
      rw [← heq]
      rw [volume_eq_prod] at hK ⊢
      rw [integral_prod_symm _ hK]
      apply integral_congr_ae
      filter_upwards with x
      change (∫ y : Plane, K (y, x)) = star (homogeneousDerivative a g x) *
        singularIntegral s v (homogeneousDerivative a f) x
      rw [singularIntegral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change (kernel s v y x : ℂ) * schwartzHomogeneous a u y * schwartzHomogeneous a (schwartzConj w) x =
        star (homogeneousDerivative a g x) * (kernel s v x y • homogeneousDerivative a f y)
      rw [kernel_symm s v y x, schwartzHomogeneous_conj ha ha₁.le, huD, hwD, Complex.real_smul]
      ring

end

theorem OMA.solution : OMA.R_mo_382656_R1.H2 := by
  intro s hs0 hs2 v hv hL _
  obtain ⟨B, hB⟩ := OMA.mo382656_root s hs0 hs2 v hv hL
  let T : OMA.S_mo_382656.Test →ₗ[ℂ] OMA.S_mo_382656.L2 :=
    { toFun := OMA.S_mo_382656.testToL2
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  refine ⟨((innerₛₗ ℂ).comp T).compl₂
      ((B : OMA.S_mo_382656.L2 →ₗ[ℂ] OMA.S_mo_382656.L2).comp T),
    ‖B‖, norm_nonneg _, fun f g => ⟨?_, ?_⟩⟩
  · change inner ℂ (OMA.S_mo_382656.testToL2 g) (B (OMA.S_mo_382656.testToL2 f)) = _
    rw [← hB f g, MeasureTheory.L2.inner_def]
    have hg : (OMA.S_mo_382656.testToL2 g : OMA.S_mo_382656.Plane → ℂ)
        =ᵐ[MeasureTheory.volume] (g : OMA.S_mo_382656.Plane → ℂ) :=
      MeasureTheory.MemLp.coeFn_toLp _
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, RCLike.inner_apply']
    rfl
  · change ‖inner ℂ (OMA.S_mo_382656.testToL2 g) (B (OMA.S_mo_382656.testToL2 f))‖ ≤ _
    calc ‖inner ℂ (OMA.S_mo_382656.testToL2 g) (B (OMA.S_mo_382656.testToL2 f))‖
        ≤ ‖OMA.S_mo_382656.testToL2 g‖ * ‖B (OMA.S_mo_382656.testToL2 f)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖OMA.S_mo_382656.testToL2 g‖ * (‖B‖ * ‖OMA.S_mo_382656.testToL2 f‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * ‖OMA.S_mo_382656.testToL2 g‖ * ‖OMA.S_mo_382656.testToL2 f‖ := by ring
