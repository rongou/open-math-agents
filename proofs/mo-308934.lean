import OMAStatements.S_mo_308934

/- The crux is the following trace inequality. For every natural number d, every
pair H and B of complex d-by-d matrices, and every real t, if H is Hermitian
and 0 ≤ B ≤ I in the positive semidefinite order, then
Re tr exp(H + t B) ≤ Re tr exp(H) + (exp t − 1) Re tr(B exp H). -/

open Matrix Unitary NormedSpace Filter Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section
namespace MatrixChernoff

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev tr {d : ℕ} (A : Mat d) := (trace A).re
abbrev mex {d : ℕ} (A : Mat d) := NormedSpace.exp A


local instance (d : ℕ) : NormedAlgebra ℚ (Mat d) where
  norm_smul_le r X := by
    rw [← Rat.cast_smul_eq_qsmul ℂ, norm_smul, Complex.norm_ratCast, ← Rat.norm_cast_real]
    rfl

local instance (d : ℕ) : NormedAlgebra ℝ (Mat d) where
  norm_smul_le r X := by
    change ‖(r : ℂ) • X‖ ≤ ‖r‖ * ‖X‖
    rw [norm_smul, Complex.norm_real]


variable {d : ℕ}

private lemma scalar_secant (a b : ℝ) :
    2 * (b - a) * (Real.exp b - Real.exp a) ≤
      (b - a)^2 * (Real.exp a + Real.exp b) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 2 * (Real.exp t - 1) ≤ t * (1 + Real.exp t) by
    have aux (x y : ℝ) (hxy : x ≤ y) :
        2 * (y - x) * (Real.exp y - Real.exp x) ≤
          (y - x)^2 * (Real.exp x + Real.exp y) := by
      have hy : Real.exp y = Real.exp x * Real.exp (y - x) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hy]
      have hh := mul_le_mul_of_nonneg_left (h (y - x) (sub_nonneg.mpr hxy))
        (show 0 ≤ (y - x) * Real.exp x by positivity)
      linarith only [hh]
    rcases le_total a b with hab | hba
    · exact aux a b hab
    · linarith only [aux b a hba]
  let g (x : ℝ) := (x - 1) * Real.exp x + 1
  let f (x : ℝ) := (x - 2) * Real.exp x + x + 2
  have dg (x : ℝ) : HasDerivAt g (x * Real.exp x) x := by
    have h := (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1
    change HasDerivAt g (1 * Real.exp x + (x - 1) * Real.exp x) x at h
    convert h using 1 <;> ring
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2
    change HasDerivAt f (1 * Real.exp x + (x - 2) * Real.exp x + 1) x at h
    convert h using 1 <;> dsimp [g] <;> ring
  have gm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun x _ => (dg x).continuousAt.continuousWithinAt
    · exact fun x _ => (dg x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(dg x).deriv]
      rw [interior_Ici] at hx
      exact mul_nonneg (Set.mem_Ioi.mp hx).le (Real.exp_nonneg _)
  have fm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun x _ => (df x).continuousAt.continuousWithinAt
    · exact fun x _ => (df x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(df x).deriv]
      rw [interior_Ici] at hx
      simpa [g] using gm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le) (Set.mem_Ioi.mp hx).le
  intro t ht
  have hh : f 0 ≤ f t := fm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp [f] at hh
  linarith only [hh]


private lemma exp_diag (v : Fin d → ℝ) :
    mex (diagonal fun i => (v i : ℂ)) = diagonal fun i => (Real.exp (v i) : ℂ) := by
  have hcont : Continuous (diagonalRingHom (Fin d) ℂ) := by
    change Continuous (diagonal : (Fin d → ℂ) → Mat d)
    fun_prop
  change NormedSpace.exp (diagonalRingHom (Fin d) ℂ (fun i => (v i : ℂ))) =
    diagonalRingHom (Fin d) ℂ (fun i => (Real.exp (v i) : ℂ))
  rw [← map_exp _ hcont]
  congr 1
  funext i
  rw [Pi.exp_def]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.ofReal_exp_ℝ_ℝ]

private lemma exp_decomp {H : Mat d} (hH : H.IsHermitian) :
    mex H = (hH.eigenvectorUnitary : Mat d) *
      diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) *
      star (hH.eigenvectorUnitary : Mat d) := by
  let U := hH.eigenvectorUnitary
  have hcont : Continuous (conjStarAlgAut ℂ (Mat d) U) := by
    change Continuous (fun X : Mat d => (U : Mat d) * X * star (U : Mat d))
    fun_prop
  unfold mex
  conv_lhs => rw [hH.spectral_theorem, ← map_exp _ hcont]
  rw [show (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Mat d) =
    diagonal (fun i => (hH.eigenvalues i : ℂ)) by rfl]
  rw [show NormedSpace.exp (diagonal fun i => (hH.eigenvalues i : ℂ)) =
    diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) from exp_diag hH.eigenvalues]
  simp [conjStarAlgAut_apply, U]


private lemma tr_sub (X Y : Mat d) : tr (X - Y) = tr X - tr Y := by
  simp [tr, Matrix.trace_sub]

private lemma tr_add (X Y : Mat d) : tr (X + Y) = tr X + tr Y := by
  simp [tr, Matrix.trace_add]

private lemma tr_smul (r : ℝ) (X : Mat d) : tr (r • X) = r * tr X := by
  simp [tr, Matrix.trace_smul, Complex.real_smul]

abbrev UMat (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

private def rot (U V : UMat d) (X : Mat d) : Mat d :=
  star (U : Mat d) * X * (V : Mat d)

private def diagonalize (U : UMat d) (a : Fin d → ℂ) : Mat d :=
  (U : Mat d) * diagonal a * star (U : Mat d)

private lemma rot_mul (U V W : UMat d) (X Y : Mat d) :
    rot U W (X * Y) = rot U V X * rot V W Y := by
  unfold rot
  rw [show star (U : Mat d) * X * (V : Mat d) *
      (star (V : Mat d) * Y * (W : Mat d)) =
      star (U : Mat d) * X * ((V : Mat d) * star (V : Mat d)) * Y * (W : Mat d) by
        simp only [mul_assoc]]
  rw [show (V : Mat d) * star (V : Mat d) = 1 from Unitary.coe_mul_star_self V, mul_one]
  simp only [mul_assoc]

private lemma rot_sub (U V : UMat d) (X Y : Mat d) :
    rot U V (X - Y) = rot U V X - rot U V Y := by
  simp [rot, mul_sub, sub_mul]

private lemma rot_diagonalize (U : UMat d) (a : Fin d → ℂ) :
    rot U U (diagonalize U a) = diagonal a := by
  calc
    _ = (star (U : Mat d) * (U : Mat d)) * diagonal a *
        (star (U : Mat d) * (U : Mat d)) := by simp only [rot, diagonalize, mul_assoc]
    _ = _ := by rw [Unitary.coe_star_mul_self, one_mul, mul_one]

private lemma rot_star (U V : UMat d) (X : Mat d) (hX : star X = X) (i j : Fin d) :
    rot V U X j i = star (rot U V X i j) := by
  have h : star (rot U V X) = rot V U X := by simp [rot, star_mul, hX, mul_assoc]
  exact (congrArg (fun M : Mat d => M j i) h).symm

private lemma tr_rot (U : UMat d) (X : Mat d) : tr (rot U U X) = tr X := by
  unfold tr rot
  rw [Matrix.trace_mul_cycle, show (U : Mat d) * star (U : Mat d) = 1 from
    Unitary.coe_mul_star_self U, one_mul]

private lemma tr_comm (X Y : Mat d) : tr (X * Y) = tr (Y * X) := by
  unfold tr
  rw [Matrix.trace_mul_comm]

private lemma tr_cycle (X Y Z : Mat d) : tr (X * Y * Z) = tr (Z * X * Y) := by
  unfold tr
  rw [Matrix.trace_mul_cycle]

private lemma tr_mixed (U V : UMat d) (X Y : Mat d) :
    tr (X * Y) = ∑ i, ∑ j, (rot U V X i j * rot V U Y j i).re := by
  rw [← tr_rot U (X * Y), rot_mul U V U]
  simp only [tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]

private lemma rot_left (U V : UMat d) (a : Fin d → ℂ) (X : Mat d) (i j : Fin d) :
    rot U V (diagonalize U a * X) i j = a i * rot U V X i j := by
  rw [rot_mul U U V, rot_diagonalize, Matrix.diagonal_mul]

private lemma rot_right (U V : UMat d) (a : Fin d → ℂ) (X : Mat d) (i j : Fin d) :
    rot U V (X * diagonalize V a) i j = rot U V X i j * a j := by
  rw [rot_mul U V V, rot_diagonalize, Matrix.mul_diagonal]

private lemma rot_diff (U V : UMat d) (a b : Fin d → ℂ) (i j : Fin d) :
    rot U V (diagonalize V b - diagonalize U a) i j =
      (b j - a i) * rot U V 1 i j := by
  rw [rot_sub, Matrix.sub_apply]
  conv_lhs =>
    rw [← one_mul (diagonalize V b), rot_right, ← mul_one (diagonalize U a), rot_left]
  ring

private lemma spectral_form {H : Mat d} (hH : H.IsHermitian) :
    H = diagonalize hH.eigenvectorUnitary (fun i => (hH.eigenvalues i : ℂ)) := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

private lemma scale_overlap (r s : ℝ) (z : ℂ) :
    ((r : ℂ) * z * ((s : ℂ) * star z)).re = r * s * Complex.normSq z := by
  rw [show (r : ℂ) * z * ((s : ℂ) * star z) =
    ((r * s : ℝ) : ℂ) * (z * star z) by push_cast; ring]
  simp [Complex.mul_conj]


private lemma exp_mix {H K : Mat d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    let D := K - H
    tr (mex H) + tr (D * mex H) ≤ tr (mex K) ∧
    2 * tr (D * (mex K - mex H)) ≤ tr ((D * D) * mex H) + tr ((D * D) * mex K) := by
  let U := hH.eigenvectorUnitary
  let V := hK.eigenvectorUnitary
  let a := hH.eigenvalues
  let b := hK.eigenvalues
  let ea := fun i => Real.exp (a i)
  let eb := fun j => Real.exp (b j)
  let W := rot U V 1
  let D := K - H
  have dH : H = diagonalize U (fun i => (a i : ℂ)) := spectral_form hH
  have dK : K = diagonalize V (fun i => (b i : ℂ)) := spectral_form hK
  have eH : mex H = diagonalize U (fun i => (ea i : ℂ)) := exp_decomp hH
  have eK : mex K = diagonalize V (fun i => (eb i : ℂ)) := exp_decomp hK
  have wstar (i j : Fin d) : rot V U 1 j i = star (W i j) :=
    rot_star U V 1 (star_one _) i j
  have hD (i j : Fin d) : rot U V D i j = ((b j - a i : ℝ) : ℂ) * W i j := by
    simpa only [Complex.ofReal_sub] using (show _ from
      (by rw [show D = K - H by rfl, dK, dH, rot_diff] :
        rot U V D i j = ((b j : ℂ) - (a i : ℂ)) * W i j))
  have hE (i j : Fin d) : rot U V (mex K - mex H) i j =
      ((eb j - ea i : ℝ) : ℂ) * W i j := by
    rw [eK, eH, rot_diff, Complex.ofReal_sub]
  have hDr (i j : Fin d) : rot V U D j i = ((b j - a i : ℝ) : ℂ) * star (W i j) := by
    have hs : star D = D := by
      change star (K - H) = K - H
      rw [star_sub, (Matrix.isHermitian_iff_isSelfAdjoint.mp hK).star_eq,
        (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).star_eq]
    rw [rot_star U V D hs, hD, star_mul]
    simp [mul_comm]
  have hEr (i j : Fin d) : rot V U (mex K - mex H) j i =
      ((eb j - ea i : ℝ) : ℂ) * star (W i j) := by
    rw [← neg_sub, show rot V U (-(mex H - mex K)) =
      -rot V U (mex H - mex K) by simp only [rot, mul_neg, neg_mul], Matrix.neg_apply,
      eH, eK, rot_diff, wstar, ← neg_mul, neg_sub, Complex.ofReal_sub]
  change tr (mex H) + tr (D * mex H) ≤ tr (mex K) ∧
    2 * tr (D * (mex K - mex H)) ≤ tr ((D * D) * mex H) + tr ((D * D) * mex K)
  constructor
  · have lform : tr (D * mex H) =
        ∑ i, ∑ j, (b j - a i) * ea i * Complex.normSq (W i j) := by
      rw [tr_comm D (mex H), ← mul_one (mex H * D), tr_mixed U V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [eH, rot_left, hD, wstar]
      convert scale_overlap (b j - a i) (ea i) (W i j) using 2 <;> ring
    have rform : tr (mex K - mex H) =
        ∑ i, ∑ j, (eb j - ea i) * Complex.normSq (W i j) := by
      rw [← mul_one (mex K - mex H), tr_mixed U V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hE, wstar]
      simpa only [Complex.ofReal_one, one_mul, mul_one] using scale_overlap (eb j - ea i) 1 (W i j)
    apply le_sub_iff_add_le'.mp
    rw [← tr_sub, lform, rform]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b j - a i))
      (Real.exp_nonneg (a i))
    rw [← Real.exp_add, show a i + (b j - a i) = b j by ring] at h
    dsimp [ea, eb]
    linarith only [h]
  · have lform : tr (D * (mex K - mex H)) =
        ∑ i, ∑ j, (b j - a i) * (eb j - ea i) * Complex.normSq (W i j) := by
      rw [tr_mixed U V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hD, hEr]
      exact scale_overlap _ _ _
    have formH : tr ((D * D) * mex H) =
        ∑ i, ∑ j, (b j - a i)^2 * ea i * Complex.normSq (W i j) := by
      rw [mul_assoc, tr_mixed U V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [eH, rot_right, hD, hDr, show ((b j - a i : ℝ) : ℂ) * star (W i j) * (ea i : ℂ) =
        (((b j - a i) * ea i : ℝ) : ℂ) * star (W i j) by push_cast; ring, scale_overlap]
      ring
    have formK : tr ((D * D) * mex K) =
        ∑ i, ∑ j, (b j - a i)^2 * eb j * Complex.normSq (W i j) := by
      have heq : tr ((D * D) * mex K) = tr (D * (mex K * D)) := by
        rw [tr_cycle, tr_comm (mex K * D) D]
      rw [heq, tr_mixed U V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [eK, rot_left, hD, hDr, show (eb j : ℂ) * (((b j - a i : ℝ) : ℂ) * star (W i j)) =
        (((b j - a i) * eb j : ℝ) : ℂ) * star (W i j) by push_cast; ring, scale_overlap]
      ring
    rw [lform, formH, formK, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (scalar_secant (a i) (b j))
      (Complex.normSq_nonneg (W i j))
    dsimp [ea, eb]
    linarith only [h]


private def trCLM (d : ℕ) : Mat d →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap

private lemma trCLM_apply (X : Mat d) : trCLM d X = tr X := rfl

private lemma trace_mul_nonneg {X Y : Mat d} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ tr (X * Y) := by
  obtain ⟨Z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY
  rw [← mul_assoc, tr_cycle]
  have hp := (Matrix.PosSemidef.mul_mul_conjTranspose_same hX.posSemidef Z).trace_nonneg
  simpa only [tr, Matrix.star_eq_conjTranspose, Complex.zero_re] using hp.1

private lemma exp_nonneg_of_hermitian {H : Mat d} (hH : H.IsHermitian) :
    0 ≤ mex H :=
  (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).exp_nonneg

private lemma deriv_right_le {f g : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) (hg : ContinuousAt g a)
    (hle : ∀ b > a, slope f a b ≤ g b) : deriv f a ≤ g a := by
  refine le_of_tendsto_of_tendsto (hf.hasDerivAt.tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE a)) (hg.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hle b hb

private lemma le_deriv_right {f g : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) (hg : ContinuousAt g a)
    (hle : ∀ b > a, g b ≤ slope f a b) : g a ≤ deriv f a := by
  refine le_of_tendsto_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (hf.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hle b hb

set_option maxHeartbeats 1200000 in
private lemma tr_step {H B : Mat d} (hH : H.IsHermitian) (hB : 0 ≤ B) (hle : B ≤ 1)
    (t : ℝ) :
    tr (mex (H + t • B)) ≤ tr (mex H) + (Real.exp t - 1) * tr (B * mex H) := by
  let F (x : ℝ) := H + x • B
  let f (x : ℝ) := tr (mex (F x))
  let g (x : ℝ) := tr (B * mex (F x))
  have hF (x : ℝ) : (F x).IsHermitian :=
    hH.add (hB.posSemidef.isHermitian.smul (IsSelfAdjoint.all x))
  have Fsub (a b : ℝ) : F b - F a = (b - a) • B := by
    simp [F, sub_smul]
  have dd (x : ℝ) : DifferentiableAt ℝ (fun y => mex (F y)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (F x)).differentiableAt.comp x (by
      dsimp [F]
      fun_prop)
  have df (x : ℝ) : DifferentiableAt ℝ f x := by
    simpa only [f, trCLM_apply, Function.comp_def] using
      (trCLM d).differentiableAt.comp x (dd x)
  have dg (x : ℝ) : DifferentiableAt ℝ g x := by
    have h : DifferentiableAt ℝ (fun y => B * mex (F y)) x :=
      (differentiableAt_const B).mul (dd x)
    simpa only [g, trCLM_apply, Function.comp_def] using (trCLM d).differentiableAt.comp x h
  have fslope (a b : ℝ) :
      f a + (b - a) * g a ≤ f b := by
    have h := (exp_mix (hF a) (hF b)).1
    simpa only [Fsub, smul_mul_assoc, tr_smul] using h
  have fderiv (a : ℝ) : HasDerivAt f (g a) a := by
    have h₁ : g a ≤ deriv f a :=
      le_deriv_right (f := f) (g := fun _ : ℝ => g a) (a := a) (df a) continuousAt_const fun b hb => by
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hb)]
        linarith only [fslope a b]
    have h₂ : deriv f a ≤ g a :=
      deriv_right_le (f := f) (g := g) (a := a) (df a) (dg a).continuousAt fun b hb => by
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hb)]
        linarith only [fslope b a]
    exact (le_antisymm h₂ h₁) ▸ (df a).hasDerivAt
  have b_sq : B * B ≤ B := by
    have hc : Commute (1 - B) B := (Commute.one_left B).sub_left (Commute.refl B)
    have := Commute.mul_nonneg (sub_nonneg.mpr hle) hB hc
    simpa only [sub_mul, one_mul, sub_nonneg] using this
  have hgBound (x : ℝ) : tr ((B * B) * mex (F x)) ≤ g x := by
    have hn := trace_mul_nonneg (sub_nonneg.mpr b_sq) (exp_nonneg_of_hermitian (hF x))
    rw [sub_mul, tr_sub] at hn
    exact sub_nonneg.mp hn
  have gslope (a b : ℝ) (hab : a < b) : slope g a b ≤ (g a + g b) / 2 := by
    have h := (exp_mix (hF a) (hF b)).2
    have hsub : tr (B * (mex (F b) - mex (F a))) = g b - g a := by
      rw [mul_sub, tr_sub]
    have ht : 0 < b - a := sub_pos.mpr hab
    have hs (r : ℝ) (M : Mat d) :
        tr (((r • B) * (r • B)) * M) = r ^ 2 * tr ((B * B) * M) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, tr_smul, pow_two]
    simp only [Fsub, hs] at h
    rw [smul_mul_assoc, tr_smul, hsub] at h
    have h' : (b - a) * (2 * (g b - g a)) ≤
        (b - a) * ((b - a) * (tr ((B * B) * mex (F a)) + tr ((B * B) * mex (F b)))) := by
      linarith only [h]
    have h'' := (mul_le_mul_iff_of_pos_left ht).mp h'
    rw [slope_def_field, div_le_iff₀ ht]
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hgBound a) (hgBound b)) ht.le
    linarith only [h'', hh]
  have gle (a : ℝ) : deriv g a ≤ g a := by
    have hcont : ContinuousAt (fun x => (g a + g x) / 2) a :=
      (continuousAt_const.add (dg a).continuousAt).div_const 2
    have hh := deriv_right_le (dg a) hcont (gslope a)
    linarith only [hh]
  have hganti : Antitone (fun x => Real.exp (-x) * g x) := by
    have hd (x : ℝ) : HasDerivAt (fun x => Real.exp (-x) * g x)
        (Real.exp (-x) * (deriv g x - g x)) x := by
      have h := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).mul (dg x).hasDerivAt
      change HasDerivAt (fun x => Real.exp (-x) * g x)
        (Real.exp (-x) * (-1) * g x + Real.exp (-x) * deriv g x) x at h
      convert h using 1 <;> ring
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (gle x))
  let q (x : ℝ) := f x - Real.exp x * g 0
  have qd (x : ℝ) : HasDerivAt q (g x - Real.exp x * g 0) x :=
    (fderiv x).sub ((Real.hasDerivAt_exp x).mul_const (g 0))
  have qsign (x : ℝ) :
      (0 ≤ x → deriv q x ≤ 0) ∧ (x ≤ 0 → 0 ≤ deriv q x) := by
    rw [(qd x).deriv, sub_nonpos, sub_nonneg]
    constructor
    · intro hx
      have h : g x / Real.exp x ≤ g 0 := by
        simpa only [Real.exp_neg, inv_mul_eq_div, neg_zero, Real.exp_zero, one_mul] using hganti hx
      simpa only [mul_comm (g 0)] using (div_le_iff₀ (Real.exp_pos x)).mp h
    · intro hx
      have h : g 0 ≤ g x / Real.exp x := by
        simpa only [Real.exp_neg, inv_mul_eq_div, neg_zero, Real.exp_zero, one_mul] using hganti hx
      simpa only [mul_comm (g 0)] using (le_div_iff₀ (Real.exp_pos x)).mp h
  have hq : q t ≤ q 0 := by
    rcases le_total 0 t with ht | ht
    · have ha : AntitoneOn q (Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ => (qd x).continuousAt.continuousWithinAt)
          (fun x _ => (qd x).differentiableAt.differentiableWithinAt) (by
            intro x hx
            rw [interior_Ici] at hx
            exact (qsign x).1 (Set.mem_Ioi.mp hx).le)
      exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    · have ha : MonotoneOn q (Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic _) (fun x _ => (qd x).continuousAt.continuousWithinAt)
          (fun x _ => (qd x).differentiableAt.differentiableWithinAt) (by
            intro x hx
            rw [interior_Iic] at hx
            exact (qsign x).2 (Set.mem_Iio.mp hx).le)
      exact ha (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
  simp only [q, f, g, F, zero_smul, add_zero, Real.exp_zero, one_mul] at hq
  linarith only [hq]

end MatrixChernoff

open Set
open scoped BigOperators

noncomputable section
namespace MatrixChernoff

private lemma expect_subtype {α E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (s : Finset α) (f : α → E) :
    (𝔼 i : s, f i) = 𝔼 i ∈ s, f i := by
  simp only [Finset.expect, Finset.univ_eq_attach, Finset.card_attach, Finset.sum_attach]

private lemma avgAction {G β E : Type} [Group G] [Fintype G] [Fintype β]
    [AddCommMonoid E] [Module ℚ≥0 E] (act : G → Equiv.Perm β)
    (ha : ∀ g h x, act (g * h) x = act g (act h x))
    (ht : ∀ x y, ∃ g, act g x = y) (x : β) (f : β → E) :
    (𝔼 g : G, f (act g x)) = 𝔼 y : β, f y := by
  letI : Nonempty β := ⟨x⟩
  have same (y : β) : (𝔼 g : G, f (act g x)) = 𝔼 g : G, f (act g y) := by
    obtain ⟨q, hq⟩ := ht x y
    exact (Fintype.expect_equiv (Equiv.mulRight q)
      (fun g : G => f (act g y)) (fun g : G => f (act g x))
      (fun g => by simp [ha, hq])).symm
  calc
    _ = 𝔼 y : β, 𝔼 g : G, f (act g y) := by simp_rw [← same, Fintype.expect_const]
    _ = 𝔼 g : G, 𝔼 y : β, f (act g y) := Finset.expect_comm _ _ _
    _ = _ := by
      have h (g : G) : (𝔼 y : β, f (act g y)) = 𝔼 y : β, f y :=
        Fintype.expect_equiv (act g) _ _ (fun _ => rfl)
      simp_rw [h, Fintype.expect_const]

private lemma avgPerm {β E : Type} [Fintype β] [DecidableEq β]
    [AddCommMonoid E] [Module ℚ≥0 E] (x : β) (f : β → E) :
    (𝔼 σ : Equiv.Perm β, f (σ x)) = 𝔼 y : β, f y :=
  avgAction id (fun _ _ _ => rfl) (fun a b => ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩) x f

private def samplePerm {N m : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm ((Finset.univ : Finset (Fin N)).powersetCard m) :=
  σ.finsetCongr.subtypeEquiv (fun s => by
    simp [Equiv.finsetCongr_apply, Finset.mem_powersetCard])

private lemma avgSamples {N m : ℕ} {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    (s : (Finset.univ : Finset (Fin N)).powersetCard m) (f : Finset (Fin N) → E) :
    (𝔼 σ : Equiv.Perm (Fin N), f ((s : Finset (Fin N)).map σ.toEmbedding)) =
      𝔼 u ∈ (Finset.univ : Finset (Fin N)).powersetCard m, f u := by
  have heq : (𝔼 σ : Equiv.Perm (Fin N), f ((s : Finset (Fin N)).map σ.toEmbedding)) =
      𝔼 u : (Finset.univ : Finset (Fin N)).powersetCard m, f u := by
    apply avgAction (samplePerm (m := m)) _ _ s (fun u => f u)
    · intro g h x
      apply Subtype.ext
      change (x : Finset (Fin N)).map (g * h).toEmbedding =
        ((x : Finset (Fin N)).map h.toEmbedding).map g.toEmbedding
      rw [Finset.map_map]
      rfl
    · intro x y
      have hx := (Finset.mem_powersetCard.mp x.property).2
      have hy := (Finset.mem_powersetCard.mp y.property).2
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq x.val y.val (hx.trans hy.symm)
      exact ⟨σ, Subtype.ext hσ⟩
  exact heq.trans (expect_subtype _ _)

private lemma avg_le_convex {α E : Type} [AddCommGroup E] [Module ℝ E]
    [Module ℚ≥0 E] [Fintype α] [Nonempty α]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) (x : α → E)
    (hx : ∀ i, x i ∈ s) :
    f (𝔼 i, x i) ≤ 𝔼 i, f (x i) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have h := hf.map_sum_le (t := Finset.univ) (w := fun _ : α => (Fintype.card α : ℝ)⁻¹)
    (p := x) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [nsmul_eq_mul, hc]) (fun i _ => hx i)
  simpa only [Finset.expect, Finset.card_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    NNRat.cast_inv, NNRat.cast_natCast, Finset.smul_sum] using h

private lemma avg_sample_sum {N m : ℕ} (hm : m ≤ N) {E : Type}
    [AddCommMonoid E] [Module ℚ≥0 E] (A : Fin N → E) :
    (𝔼 s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i ∈ s, A i) =
      m • (𝔼 i, A i) := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N))) (by simpa using hm)
  let S : (Finset.univ : Finset (Fin N)).powersetCard m :=
    ⟨s, Finset.mem_powersetCard.mpr ⟨hs, hcard⟩⟩
  rw [← avgSamples S]
  change (𝔼 σ : Equiv.Perm (Fin N), ∑ i ∈ s.map σ.toEmbedding, A i) = _
  simp only [Finset.sum_map, Equiv.coe_toEmbedding]
  rw [Finset.expect_sum_comm]
  simp_rw [avgPerm]
  rw [Finset.sum_const, hcard]

private lemma sampling_comparison {N m : ℕ} (hm : m ≤ N) {E : Type}
    [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E] {C : Set E}
    (subspace : Submodule ℝ E) (hC : C = subspace)
    (A : Fin N → E) (hA : ∀ i, A i ∈ C) (f : E → ℝ) (hf : ConvexOn ℝ C f) :
    (𝔼 s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, f (∑ i ∈ s, A i)) ≤
      𝔼 x : Fin m → Fin N, f (∑ j, A (x j)) := by
  subst C
  classical
  let S := (Finset.univ : Finset (Fin N)).powersetCard m
  let Y (s : Finset (Fin N)) := ∑ i ∈ s, A i
  let F (x : Fin m → Fin N) := f (∑ j, A (x j))
  have hpaths (x : Fin m → Fin N) :
      (𝔼 s ∈ S, f (Y s)) ≤ 𝔼 σ : Equiv.Perm (Fin N), F (σ ∘ x) := by
    obtain ⟨s, hxs, hs, hcard⟩ := Finset.exists_subsuperset_card_eq
      (s := Finset.univ.image x) (t := Finset.univ) (n := m) (Finset.subset_univ _)
      (Finset.card_image_le.trans (by simp)) (by simpa using hm)
    let s0 : S := ⟨s, Finset.mem_powersetCard.mpr ⟨hs, hcard⟩⟩
    let y (j : Fin m) : s := ⟨x j, hxs (Finset.mem_image_of_mem x (Finset.mem_univ j))⟩
    let ext (τ : Equiv.Perm s) : Equiv.Perm (Fin N) := τ.extendDomain (Equiv.refl s)
    have hext (τ : Equiv.Perm s) (j : Fin m) : ext τ (x j) = (τ (y j) : Fin N) :=
      Equiv.Perm.extendDomain_apply_image τ (Equiv.refl s) (y j)
    have bary (σ : Equiv.Perm (Fin N)) :
        (𝔼 τ : Equiv.Perm s, ∑ j, A (σ (ext τ (x j)))) = Y (s.map σ.toEmbedding) := by
      rw [Finset.expect_sum_comm]
      have hv (j : Fin m) : (𝔼 τ : Equiv.Perm s, A (σ (ext τ (x j)))) =
          𝔼 z ∈ s, A (σ z) := by
        calc
          _ = 𝔼 τ : Equiv.Perm s, A (σ (τ (y j) : Fin N)) :=
            Finset.expect_congr rfl (fun τ _ => by rw [hext])
          _ = 𝔼 z : s, A (σ z) := avgPerm (y j) (fun z : s => A (σ z))
          _ = _ := expect_subtype s (fun z => A (σ z))
      simp_rw [hv]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Y, Finset.sum_map,
        Equiv.coe_toEmbedding, ← hcard, Finset.card_smul_expect]
    have hpoint (σ : Equiv.Perm (Fin N)) :
        f (Y (s.map σ.toEmbedding)) ≤ 𝔼 τ : Equiv.Perm s, F ((σ * ext τ) ∘ x) := by
      rw [← bary]
      exact avg_le_convex hf (fun τ => ∑ j, A (σ (ext τ (x j))))
        (fun τ => Submodule.sum_mem _ fun j _ => hA _)
    rw [← avgSamples s0 (fun s => f (Y s))]
    refine (Finset.expect_le_expect (fun σ _ => hpoint σ)).trans ?_
    rw [Finset.expect_comm]
    have phase (τ : Equiv.Perm s) :
        (𝔼 σ : Equiv.Perm (Fin N), F ((σ * ext τ) ∘ x)) =
          𝔼 σ : Equiv.Perm (Fin N), F (σ ∘ x) :=
      Fintype.expect_equiv (Equiv.mulRight (ext τ)) _ _ (fun _ => rfl)
    simp_rw [phase, Fintype.expect_const]
    exact le_rfl
  have : Nonempty (Fin m → Fin N) := ⟨fun j => j.castLE hm⟩
  refine (Finset.le_expect Finset.univ_nonempty (fun x _ => hpaths x)).trans ?_
  rw [Finset.expect_comm]
  have h (σ : Equiv.Perm (Fin N)) :
      (𝔼 x : Fin m → Fin N, F (σ ∘ x)) = 𝔼 x : Fin m → Fin N, F x :=
    Fintype.expect_equiv (Equiv.piCongrRight (fun _ : Fin m => σ)) _ _ (fun _ => rfl)
  simp_rw [h, Fintype.expect_const]
  exact le_rfl

end MatrixChernoff

open scoped BigOperators
open Set

noncomputable section
namespace MatrixChernoff

private lemma exp_mean_bound {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {a c D : ℝ} (hD : 0 < D)
    (h : (𝔼 i ∈ s, Real.exp (a * f i)) ≤ D * Real.exp c) :
    a * (𝔼 i ∈ s, f i) ≤ Real.log D + c := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hj := convexOn_exp.map_sum_le (t := s)
    (w := fun _ => (s.card : ℝ)⁻¹) (p := fun i => a * f i)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [nsmul_eq_mul, hc]) (fun _ _ => Set.mem_univ _)
  have hj' : Real.exp (𝔼 i ∈ s, a * f i) ≤ 𝔼 i ∈ s, Real.exp (a * f i) := by
    simpa only [Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℝ,
      NNRat.cast_inv, NNRat.cast_natCast, Finset.smul_sum] using hj
  have hh := Real.log_le_log (Real.exp_pos _) (hj'.trans h)
  rw [Real.log_exp, Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp, ← Finset.mul_expect] at hh
  exact hh

private lemma exp_tail_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    {a c D r : ℝ} (ha : 0 ≤ a)
    (h : (𝔼 i ∈ s, Real.exp (a * f i)) ≤ D * Real.exp c) :
    (𝔼 i ∈ s, if r ≤ f i then (1 : ℝ) else 0) ≤ D * Real.exp (c - a * r) := by
  classical
  calc
    _ ≤ 𝔼 i ∈ s, Real.exp (-(a * r)) * Real.exp (a * f i) := by
      apply Finset.expect_le_expect
      intro i _
      by_cases hi : r ≤ f i
      · rw [if_pos hi, ← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hi ha])
      · rw [if_neg hi]
        positivity
    _ = Real.exp (-(a * r)) * (𝔼 i ∈ s, Real.exp (a * f i)) := (Finset.mul_expect ..).symm
    _ ≤ Real.exp (-(a * r)) * (D * Real.exp c) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma rpow_exp_ratio (b u v z : ℝ) (hb : 0 < b) :
    (Real.exp u / b ^ v) ^ z = Real.exp ((u - v * Real.log b) * z) := by
  have hp : 0 < b ^ v := Real.rpow_pos_of_pos hb _
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hp),
    Real.log_div (Real.exp_pos _).ne' hp.ne',
    Real.log_exp, Real.log_rpow hb, mul_comm v]

set_option maxHeartbeats 550000 in
private lemma finish {α : Type*} (s : Finset α) (hs : s.Nonempty) (fmin fmax : α → ℝ)
    {D L μmin μmax : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hmin : ∀ t : ℝ, t ≤ 0 →
      (𝔼 i ∈ s, Real.exp ((t / L) * fmin i)) ≤ D * Real.exp ((Real.exp t - 1) / L * μmin))
    (hmax : ∀ t : ℝ, 0 ≤ t →
      (𝔼 i ∈ s, Real.exp ((t / L) * fmax i)) ≤ D * Real.exp ((Real.exp t - 1) / L * μmax)) :
    (∀ θ : ℝ, 0 < θ →
      (1 - Real.exp (-θ)) / θ * μmin - L / θ * Real.log D ≤
        (𝔼 i ∈ s, fmin i) ∧
      (𝔼 i ∈ s, fmax i) ≤
        (Real.exp θ - 1) / θ * μmax + L / θ * Real.log D) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      (𝔼 i ∈ s, if fmin i ≤ (1 - ε) * μmin then (1 : ℝ) else 0) ≤
        D * (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ (μmin / L)) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      (𝔼 i ∈ s, if (1 + ε) * μmax ≤ fmax i then (1 : ℝ) else 0) ≤
        D * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (μmax / L)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    have ht : 0 < θ / L := div_pos hθ hL
    have hl := exp_mean_bound s hs fmin hD (hmin (-θ) (neg_nonpos.mpr hθ.le))
    have hu := exp_mean_bound s hs fmax hD (hmax θ hθ.le)
    constructor
    · rw [show (1 - Real.exp (-θ)) / θ * μmin - L / θ * Real.log D =
        -(Real.log D + (Real.exp (-θ) - 1) / L * μmin) / (θ / L) by
          field_simp; ring, div_le_iff₀ ht]
      rw [neg_div] at hl
      linarith only [hl]
    · rw [show (Real.exp θ - 1) / θ * μmax + L / θ * Real.log D =
        (Real.log D + (Real.exp θ - 1) / L * μmax) / (θ / L) by
          field_simp; ring, le_div_iff₀ ht]
      linarith only [hu]
  · intro ε hε hε'
    have hb : 0 < 1 - ε := sub_pos.mpr hε'
    have ht : Real.log (1 - ε) ≤ 0 := Real.log_nonpos hb.le (by linarith)
    have ha : 0 ≤ -(Real.log (1 - ε) / L) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ht hL.le)
    have h := hmin (Real.log (1 - ε)) ht
    rw [Real.exp_log hb, show 1 - ε - 1 = -ε by ring] at h
    have hh := exp_tail_bound s (fun i => -fmin i) (r := -((1 - ε) * μmin))
      (D := D) (c := -ε / L * μmin) ha (by simpa only [neg_mul_neg] using h)
    simp only [neg_le_neg_iff] at hh
    rw [rpow_exp_ratio _ _ _ _ hb]
    convert hh using 3 <;> (try simp only [neg_mul_neg]) <;> ring
  · intro ε hε
    have hb : 0 < 1 + ε := by linarith
    have ht : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
    have h := hmax (Real.log (1 + ε)) ht
    rw [Real.exp_log hb, show 1 + ε - 1 = ε by ring] at h
    have hh := exp_tail_bound s fmax (r := (1 + ε) * μmax) (div_nonneg ht hL.le) h
    rw [rpow_exp_ratio _ _ _ _ hb]
    convert hh using 3 <;> ring

end MatrixChernoff
namespace MatrixChernoff

open OMA.S_mo_308934
open scoped Pointwise

variable {d : ℕ}

private def hermitianSub (d : ℕ) : Submodule ℝ (Mat d) where
  carrier := {A | A.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hx hy := hx.add hy
  smul_mem' a _ hx := hx.smul (IsSelfAdjoint.all a)

private lemma mem_hermitianSub {H : Mat d} : H ∈ hermitianSub d ↔ H.IsHermitian := Iff.rfl

private lemma trace_convex :
    ConvexOn ℝ (hermitianSub d : Set (Mat d)) (fun H => tr (mex H)) := by
  refine ⟨(hermitianSub d).convex, ?_⟩
  intro X hX Y hY a b ha hb hab
  let Z := a • X + b • Y
  have hz : Z.IsHermitian := (mem_hermitianSub.mp hX).smul (IsSelfAdjoint.all a) |>.add
    ((mem_hermitianSub.mp hY).smul (IsSelfAdjoint.all b))
  have hzero : a • (X - Z) + b • (Y - Z) = 0 := calc
    _ = Z - (a + b) • Z := by rw [smul_sub, smul_sub, add_smul]; dsimp [Z]; abel
    _ = 0 := by rw [hab, one_smul, sub_self]
  have hlin : a * tr ((X - Z) * mex Z) + b * tr ((Y - Z) * mex Z) = 0 := by
    rw [← tr_smul, ← tr_smul, ← tr_add, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul,
      hzero, zero_mul]
    simp [tr]
  have h₁ := mul_le_mul_of_nonneg_left (exp_mix hz (mem_hermitianSub.mp hX)).1 ha
  have h₂ := mul_le_mul_of_nonneg_left (exp_mix hz (mem_hermitianSub.mp hY)).1 hb
  have hh : a * tr (mex Z) + b * tr (mex Z) = tr (mex Z) := by rw [← add_mul, hab, one_mul]
  change tr (mex Z) ≤ a * tr (mex X) + b * tr (mex Y)
  linarith only [h₁, h₂, hlin, hh]

private lemma matrix_smul_mono {X Y : Mat d} {a : ℝ} (ha : 0 ≤ a) (h : X ≤ Y) :
    a • X ≤ a • Y := by
  apply sub_nonneg.mp
  rw [← smul_sub]
  exact ((sub_nonneg.mpr h).posSemidef.smul ha).nonneg

private lemma matrix_smul_anti {X Y : Mat d} {a : ℝ} (ha : a ≤ 0) (h : X ≤ Y) :
    a • Y ≤ a • X := by
  have hh := matrix_smul_mono (neg_nonneg.mpr ha) h
  simpa only [neg_smul, neg_le_neg_iff] using hh

private lemma trace_exp_nonneg {H : Mat d} (hH : H.IsHermitian) : 0 ≤ tr (mex H) := by
  simpa only [one_mul] using trace_mul_nonneg (X := (1 : Mat d)) zero_le_one
    (exp_nonneg_of_hermitian hH)

private lemma iid_bound {N : ℕ} [Nonempty (Fin N)] (B : Fin N → Mat d)
    (hb₀ : ∀ i, 0 ≤ B i) (hb₁ : ∀ i, B i ≤ 1) (t q : ℝ)
    (hc : (Real.exp t - 1) • (𝔼 i, B i) ≤ q • (1 : Mat d))
    (n : ℕ) (H : Mat d) (hH : H.IsHermitian) :
    (𝔼 x : Fin n → Fin N, tr (mex (H + ∑ j, t • B (x j)))) ≤
      Real.exp ((n : ℝ) * q) * tr (mex H) := by
  classical
  have step (X : Mat d) (hX : X.IsHermitian) :
      (𝔼 i, tr (mex (X + t • B i))) ≤ Real.exp q * tr (mex X) := by
    let E := mex X
    have ht : (𝔼 i, tr (B i * E)) = tr ((𝔼 i, B i) * E) := by
      rw [Finset.expect_mul]
      exact (map_expect ((trCLM d).toLinearMap.restrictScalars ℚ≥0)
        (fun i => B i * E) Finset.univ).symm
    have hn := trace_mul_nonneg (sub_nonneg.mpr hc) (exp_nonneg_of_hermitian hX)
    rw [sub_mul, tr_sub, smul_mul_assoc, one_mul, tr_smul, smul_mul_assoc, tr_smul] at hn
    calc
      _ ≤ 𝔼 i, (tr E + (Real.exp t - 1) * tr (B i * E)) :=
        Finset.expect_le_expect fun i _ => tr_step hX (hb₀ i) (hb₁ i) t
      _ = tr E + (Real.exp t - 1) * tr ((𝔼 i, B i) * E) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, ht]
      _ ≤ (q + 1) * tr E := by linarith only [hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp q) (trace_exp_nonneg hX)
  induction n generalizing H with
  | zero => simp [Fintype.expect_const]
  | succ n ih =>
    rw [← Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin N))
      (fun p => tr (mex ((H + t • B p.1) + ∑ j, t • B (p.2 j)))) _
      (fun p => by simp [Fin.consEquiv, Fin.sum_univ_succ, add_assoc])]
    rw [← Finset.univ_product_univ, Finset.expect_product' Finset.univ Finset.univ
      (fun (i : Fin N) (y : Fin n → Fin N) => tr (mex ((H + t • B i) + ∑ j, t • B (y j))))]
    calc
      _ ≤ 𝔼 i, Real.exp ((n : ℝ) * q) * tr (mex (H + t • B i)) :=
        Finset.expect_le_expect fun i _ =>
          ih _ (hH.add ((hb₀ i).posSemidef.isHermitian.smul (IsSelfAdjoint.all t)))
      _ = Real.exp ((n : ℝ) * q) * (𝔼 i, tr (mex (H + t • B i))) :=
        (Finset.mul_expect ..).symm
      _ ≤ Real.exp ((n : ℝ) * q) * (Real.exp q * tr (mex H)) :=
        mul_le_mul_of_nonneg_left (step H hH) (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

private lemma spectrum_nonempty [Nonempty (Fin d)] {H : Mat d} (hH : H.IsHermitian) :
    (spectrum ℝ H).Nonempty := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

private lemma eig_order {H : Mat d} (hH : H.IsHermitian) :
    lambdaMin H • (1 : Mat d) ≤ H ∧ H ≤ lambdaMax H • (1 : Mat d) := by
  constructor
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_le_of_le_spectrum (fun _ hx => csInf_le H.finite_real_spectrum.bddBelow hx)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hH)
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact le_algebraMap_of_spectrum_le (fun _ hx => le_csSup H.finite_real_spectrum.bddAbove hx)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hH)

private lemma exp_mem_le_trace {H : Mat d} (hH : H.IsHermitian) {x : ℝ}
    (hx : x ∈ spectrum ℝ H) : Real.exp x ≤ tr (mex H) := by
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [exp_decomp hH, tr_cycle, Unitary.coe_star_mul_self, one_mul]
  simp only [tr, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  exact Finset.single_le_sum (fun j _ => Real.exp_nonneg _) (Finset.mem_univ i)

private lemma scaled_exp_mem_le_trace [Nonempty (Fin d)] {H : Mat d}
    (hH : H.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ H) (a : ℝ) :
    Real.exp (a * x) ≤ tr (mex (a • H)) := by
  apply exp_mem_le_trace (hH.smul (IsSelfAdjoint.all a))
  rw [spectrum.smul_eq_smul a H (spectrum_nonempty hH)]
  exact Set.smul_mem_smul_set hx

end MatrixChernoff
namespace MatrixChernoff

open OMA.S_mo_308934

variable {d : ℕ}

private lemma hermitian_expect {ι : Type*} (s : Finset ι) (f : ι → Mat d)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (𝔼 i ∈ s, f i).IsHermitian := by
  apply mem_hermitianSub.mp
  rw [Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  exact (hermitianSub d).smul_mem _ ((hermitianSub d).sum_mem fun i hi =>
    mem_hermitianSub.mpr (hf i hi))

set_option maxHeartbeats 700000 in
private lemma sample_trace_moment {N m : ℕ} [Nonempty (Fin N)] (hm₀ : 0 < m) (hm : m ≤ N)
    (A : Fin N → Mat d) {L : ℝ} (hL : 0 < L)
    (hA₀ : ∀ i, 0 ≤ A i) (hA₁ : ∀ i, A i ≤ L • (1 : Mat d))
    (t μ : ℝ)
    (hc : (Real.exp t - 1) •
      (𝔼 s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ i ∈ s, A i) ≤
        ((Real.exp t - 1) * μ) • (1 : Mat d)) :
    (𝔼 s ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      tr (mex ((t / L) • ∑ i ∈ s, A i))) ≤
      (d : ℝ) * Real.exp ((Real.exp t - 1) / L * μ) := by
  classical
  let B (i : Fin N) := L⁻¹ • A i
  let q := ((Real.exp t - 1) * μ) / ((m : ℝ) * L)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hb₀ (i : Fin N) : 0 ≤ B i := ((hA₀ i).posSemidef.smul (inv_nonneg.mpr hL.le)).nonneg
  have hb₁ (i : Fin N) : B i ≤ 1 := by
    have h := matrix_smul_mono (inv_nonneg.mpr hL.le) (hA₁ i)
    simpa only [smul_smul, inv_mul_cancel₀ hL.ne', one_smul] using h
  have hcB : (Real.exp t - 1) • (𝔼 i, B i) ≤ q • (1 : Mat d) := by
    rw [avg_sample_sum hm, ← Nat.cast_smul_eq_nsmul ℝ] at hc
    have h := matrix_smul_mono (inv_nonneg.mpr (mul_pos hm' hL).le) hc
    simp only [smul_smul, mul_assoc] at h
    have hleft : ((m : ℝ) * L)⁻¹ * ((Real.exp t - 1) * (m : ℝ)) =
        (Real.exp t - 1) * L⁻¹ := by
      field_simp
    have hright : ((m : ℝ) * L)⁻¹ * ((Real.exp t - 1) * μ) = q := by
      dsimp [q]
      ring
    rw [hleft, hright] at h
    dsimp [B]
    rw [← Finset.smul_expect, smul_smul]
    exact h
  have htB (i : Fin N) : t • B i ∈ hermitianSub d :=
    mem_hermitianSub.mpr ((hb₀ i).posSemidef.isHermitian.smul (IsSelfAdjoint.all t))
  have hcmp := sampling_comparison hm (hermitianSub d) rfl (fun i => t • B i) htB
    (fun H => tr (mex H)) trace_convex
  have hsum (s : Finset (Fin N)) :
      (∑ i ∈ s, t • B i) = (t / L) • ∑ i ∈ s, A i := by
    simp only [B, smul_smul, div_eq_mul_inv, Finset.smul_sum]
  simp only [hsum] at hcmp
  have hbound := iid_bound B hb₀ hb₁ t q hcB m 0 Matrix.isHermitian_zero
  rw [show (m : ℝ) * q = (Real.exp t - 1) / L * μ by dsimp [q]; field_simp] at hbound
  have hone : tr (mex (0 : Mat d)) = (d : ℝ) := by
    simp [mex, tr, Matrix.trace_one]
  simp only [zero_add, hone] at hbound
  simpa only [mul_comm (Real.exp _)] using hcmp.trans hbound

end MatrixChernoff

open MatrixChernoff OMA.S_mo_308934 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_308934.main := by
  intro d N m hd hm₀ hm A L hL hA
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le (by omega : 0 < m) hm⟩⟩
  let S := (Finset.univ : Finset (Fin N)).powersetCard m
  let Y (s : Finset (Fin N)) := ∑ i ∈ s, A i
  let EY := 𝔼 s ∈ S, Y s
  have hS : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hm)
  have hY (s : Finset (Fin N)) : (Y s).IsHermitian := mem_hermitianSub.mp
    ((hermitianSub d).sum_mem (fun i _ => mem_hermitianSub.mpr (hA i).1.isHermitian))
  have hEY : EY.IsHermitian := hermitian_expect S Y (fun s _ => hY s)
  have hA₀ (i : Fin N) : 0 ≤ A i := (hA i).1.nonneg
  have hA₁ (i : Fin N) : A i ≤ L • (1 : Mat d) := by
    exact (eig_order (hA i).1.isHermitian).2.trans (by
      apply sub_nonneg.mp
      rw [← sub_smul]
      exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hA i).2)).nonneg)
  have moment (f : Finset (Fin N) → ℝ) (hf : ∀ s, f s ∈ spectrum ℝ (Y s)) (t μ : ℝ)
      (hc : (Real.exp t - 1) • EY ≤ ((Real.exp t - 1) * μ) • (1 : Mat d)) :
      (𝔼 s ∈ S, Real.exp (t / L * f s)) ≤
        (d : ℝ) * Real.exp ((Real.exp t - 1) / L * μ) := by
    exact (Finset.expect_le_expect (fun s _ => scaled_exp_mem_le_trace (hY s) (hf s) (t / L))).trans
      (sample_trace_moment (by omega : 0 < m) hm A hL hA₀ hA₁ t μ hc)
  apply finish S hS (fun s => lambdaMin (Y s)) (fun s => lambdaMax (Y s))
    (by exact_mod_cast hd) hL
  · intro t ht
    apply moment _ (fun s => (spectrum_nonempty (hY s)).csInf_mem (Y s).finite_real_spectrum)
    rw [← smul_smul]
    exact matrix_smul_anti (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)) (eig_order hEY).1
  · intro t ht
    apply moment _ (fun s => (spectrum_nonempty (hY s)).csSup_mem (Y s).finite_real_spectrum)
    rw [← smul_smul]
    exact matrix_smul_mono (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)) (eig_order hEY).2
