import OMAReductions.R_mo_101134_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-101134.lean (author @bigdegenenergy)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_101134), followed by this step's proof.


open OMA.S_mo_101134

namespace OMA.P_mo_101134

open MeasureTheory Manifold Set Filter Metric
open scoped ENNReal NNReal ContDiff Convolution Topology Pointwise

section Rescale

variable {n : ℕ}

lemma rescale_contDiff {φ : E n → ℝ} (hφ : IsStandardMollifier φ) (ℓ : ℝ) :
    ContDiff ℝ ∞ (rescale φ ℓ) := by
  unfold rescale
  exact contDiff_const.mul (hφ.1.comp (contDiff_id.const_smul ℓ⁻¹))

lemma tsupport_rescale_subset {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    tsupport (rescale φ ℓ) ⊆ closedBall 0 ℓ := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [Function.mem_support, rescale] at hx
  have hφx : φ (ℓ⁻¹ • x) ≠ 0 := right_ne_zero_of_mul hx
  have hmem : ℓ⁻¹ • x ∈ closedBall (0 : E n) 1 := hφ.2.2.2.1 (subset_closure hφx)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ)] at hmem
  rw [mem_closedBall_zero_iff]
  have := mul_le_mul_of_nonneg_left hmem hℓ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul, mul_one] at this

lemma hasCompactSupport_rescale {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasCompactSupport (rescale φ ℓ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ℓ)
    (subset_closure.trans (tsupport_rescale_subset hφ hℓ))

lemma rescale_nonneg {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E n) :
    0 ≤ rescale φ ℓ x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hℓ.le n)) (hφ.2.1 _)

lemma rescale_even {φ : E n → ℝ} (hφ : IsStandardMollifier φ) (ℓ : ℝ) (x : E n) :
    rescale φ ℓ (-x) = rescale φ ℓ x := by
  simp [rescale, smul_neg, hφ.2.2.1]

lemma integral_rescale {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x : E n, rescale φ ℓ x = 1 := by
  unfold rescale
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume φ hℓ.le]
  rw [finrank_euclideanSpace_fin, smul_eq_mul, hφ.2.2.2.2, mul_one,
    inv_mul_cancel₀ (pow_ne_zero n hℓ.ne')]

end Rescale

section ConvDeriv

variable {n : ℕ}

lemma lsmul_precompR_eq {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    (ContinuousLinearMap.lsmul ℝ ℝ (E := E')).precompR (E n) =
      ContinuousLinearMap.lsmul ℝ ℝ (E := E n →L[ℝ] E') := by
  ext c A v
  rfl

lemma norm_iteratedFDeriv_convolution_right_le
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E n → ℝ} {g : E n → E'} (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g) (k : ℕ) (x₀ : E n) :
    ‖iteratedFDeriv ℝ k (convolution f g (ContinuousLinearMap.lsmul ℝ ℝ (E := E')) volume) x₀‖ ≤
      ∫ t : E n, ‖f t‖ * ‖iteratedFDeriv ℝ k g (x₀ - t)‖ := by
  induction k generalizing E' g with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    simp only [norm_iteratedFDeriv_zero, convolution_def, ContinuousLinearMap.lsmul_apply]
    calc ‖∫ t : E n, f t • g (x₀ - t)‖
        ≤ ∫ t : E n, ‖f t • g (x₀ - t)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : E n, ‖f t‖ * ‖g (x₀ - t)‖ := by simp_rw [norm_smul]
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (convolution f g (ContinuousLinearMap.lsmul ℝ ℝ (E := E')) volume) =
        convolution f (fderiv ℝ g) (ContinuousLinearMap.lsmul ℝ ℝ (E := E n →L[ℝ] E')) volume := by
      ext x
      have h := hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ (E := E')) hf
        (hg.of_le (by simp)) x
      rw [h.fderiv, lsmul_precompR_eq]
    rw [hfd]
    have hstep := ih (hcg.fderiv (𝕜 := ℝ)) (hg.fderiv_right (m := ∞) (by simp))
    simpa only [norm_iteratedFDeriv_fderiv] using hstep

lemma norm_second_diff_le {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E n → E'} (hf : ContDiff ℝ ∞ f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z : E n, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) (x₀ y : E n) :
    ‖f (x₀ + y) + f (x₀ - y) - (2 : ℝ) • f x₀‖ ≤ 2 * M * ‖y‖ ^ 2 := by
  let γ : ℝ → E' := fun t => f (x₀ + t • y) + f (x₀ - t • y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
      (fderiv ℝ f (x₀ + t • y) y - fderiv ℝ f (x₀ - t • y) y) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x₀ + s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y |>.const_add x₀
    have h2 : HasDerivAt (fun s : ℝ => x₀ - s • y) (-y) t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_sub x₀
    have hf1 := ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1)
    have hf2 := ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t h2)
    convert hf1.add hf2 using 1
    · ext s; simp [γ, sub_eq_add_neg]
    · simp [map_neg, sub_eq_add_neg]
  have hdiff_fd : ∀ z : E n, DifferentiableAt ℝ (fderiv ℝ f) z :=
    fun z => ((hf.fderiv_right (m := 1) (by decide)).differentiable (by simp)).differentiableAt
  have hnorm_ffd : ∀ z : E n, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := by
    intro z
    have h2 : ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (n := 1) (x := z)
      rw [norm_iteratedFDeriv_one] at this
      exact this
    rw [h2]
    exact hbound z
  have hγ_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ 2 * M * ‖y‖ ^ 2 := by
    intro t ht
    rw [(hγ_deriv t).deriv]
    have hsub : fderiv ℝ f (x₀ + t • y) y - fderiv ℝ f (x₀ - t • y) y =
        (fderiv ℝ f (x₀ + t • y) - fderiv ℝ f (x₀ - t • y)) y := rfl
    rw [hsub]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
      (fun z _ => hdiff_fd z) (fun z _ => hnorm_ffd z) convex_univ
      (mem_univ (x₀ - t • y)) (mem_univ (x₀ + t • y))
    have hdist : ‖(x₀ + t • y) - (x₀ - t • y)‖ ≤ 2 * ‖y‖ := by
      have : (x₀ + t • y) - (x₀ - t • y) = (2 * t) • y := by
        rw [mul_smul, two_smul]
        abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg y]
    calc ‖(fderiv ℝ f (x₀ + t • y) - fderiv ℝ f (x₀ - t • y)) y‖
        ≤ ‖fderiv ℝ f (x₀ + t • y) - fderiv ℝ f (x₀ - t • y)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖(x₀ + t • y) - (x₀ - t • y)‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right hmvt (norm_nonneg y)
      _ ≤ (M * (2 * ‖y‖)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hM) (norm_nonneg y)
      _ = 2 * M * ‖y‖ ^ 2 := by ring
  have hmain := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ)
    (fun t _ => (hγ_deriv t).differentiableAt) hγ_bound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = (2 : ℝ) • f x₀ := by simp [γ, two_smul]
  have hγ1 : γ 1 = f (x₀ + y) + f (x₀ - y) := by simp [γ]
  rw [hγ1, hγ0] at hmain
  simpa using hmain

lemma norm_iteratedFDeriv_sub_conv_le
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E n → E'} {g : E n → ℝ} (hcf : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (hcg : HasCompactSupport g) (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_even : ∀ y, g (-y) = g y) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hg_supp : tsupport g ⊆ closedBall 0 ℓ) (hg_int : ∫ y, g y = 1)
    (k : ℕ) (x₀ : E n) :
    ‖iteratedFDeriv ℝ k
      (fun x => f x - convolution g f (ContinuousLinearMap.lsmul ℝ ℝ (E := E')) volume x) x₀‖ ≤
      (⨆ z : E n, ‖iteratedFDeriv ℝ (k + 2) f z‖) * ℓ ^ 2 := by
  induction k generalizing E' f with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    set M := ⨆ z : E n, ‖iteratedFDeriv ℝ 2 f z‖
    have hbdd : BddAbove (range fun z : E n => ‖iteratedFDeriv ℝ 2 f z‖) := by
      have hcs : HasCompactSupport (iteratedFDeriv ℝ 2 f) :=
        hcf.iteratedFDeriv (𝕜 := ℝ) 2
      have hcont : Continuous (iteratedFDeriv ℝ 2 f) :=
        hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
      obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
      exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
    have hM_ge : ∀ z : E n, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M := fun z => le_ciSup hbdd z
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM_ge 0)
    have hint_g : Integrable g := hg_cont.integrable_of_hasCompactSupport hcg
    have hint_gf : Integrable (fun y : E n => g y • f (x₀ - y)) := by
      refine (hg_cont.smul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      exact hcg.smul_right
    have hint_gf_add : Integrable (fun y : E n => g y • f (x₀ + y)) := by
      refine (hg_cont.smul (hf.continuous.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport ?_
      exact hcg.smul_right
    have hint_gc : Integrable (fun y : E n => g y • f x₀) := hint_g.smul_const (f x₀)
    have h1 : f x₀ = ∫ y : E n, g y • f x₀ := by
      rw [integral_smul_const, hg_int, one_smul]
    have hsub : f x₀ - ∫ y : E n, g y • f (x₀ - y) =
        ∫ y : E n, g y • (f x₀ - f (x₀ - y)) := by
      conv_lhs => rw [h1]
      rw [← integral_sub hint_gc hint_gf]
      congr 1; ext y; rw [smul_sub]
    have heven_int : ∫ y : E n, g y • (f x₀ - f (x₀ - y)) =
        ∫ y : E n, g y • (f x₀ - f (x₀ + y)) := by
      rw [← integral_neg_eq_self (fun y => g y • (f x₀ - f (x₀ - y)))]
      congr 1; ext y; rw [hg_even y, sub_neg_eq_add]
    have hhalf : f x₀ - ∫ y : E n, g y • f (x₀ - y) =
        (2 : ℝ)⁻¹ • (∫ y : E n, g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))) := by
      rw [hsub]
      have hint_sub1 : Integrable (fun y : E n => g y • (f x₀ - f (x₀ - y))) := by
        convert hint_gc.sub hint_gf using 1; ext y; rw [smul_sub]; rfl
      have hint_sub2 : Integrable (fun y : E n => g y • (f x₀ - f (x₀ + y))) := by
        convert hint_gc.sub hint_gf_add using 1; ext y; rw [smul_sub]; rfl
      set I := ∫ y : E n, g y • (f x₀ - f (x₀ - y))
      set J := ∫ y : E n, g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))
      have hsum : I + I = J := by
        conv_lhs => rhs; rw [heven_int]
        refine (integral_add hint_sub1 hint_sub2).symm.trans ?_
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← smul_add, two_smul ℝ]
        congr 1; abel
      change I = (2 : ℝ)⁻¹ • J
      rw [← hsum, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hhalf, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr two_pos)]
    have hpt : ∀ y : E n, ‖g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))‖ ≤
        (2 * M * ℓ ^ 2) * g y := by
      intro y
      rw [norm_smul, Real.norm_of_nonneg (hg_nn y)]
      by_cases hy : ‖y‖ ≤ ℓ
      · have hsd := norm_second_diff_le hf hM_nn hM_ge x₀ y
        have hneg : ‖(2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y)‖ =
            ‖f (x₀ + y) + f (x₀ - y) - (2 : ℝ) • f x₀‖ := by
          rw [← norm_neg]; congr 1; abel
        rw [hneg]
        calc g y * ‖f (x₀ + y) + f (x₀ - y) - (2 : ℝ) • f x₀‖
            ≤ g y * (2 * M * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hsd (hg_nn y)
          _ ≤ g y * (2 * M * ℓ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (hg_nn y)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2) (by positivity)
          _ = (2 * M * ℓ ^ 2) * g y := mul_comm _ _
      · have hgy : g y = 0 := by
          by_contra hne
          have hmem : y ∈ closedBall (0 : E n) ℓ := hg_supp (subset_closure hne)
          rw [mem_closedBall_zero_iff] at hmem
          exact hy hmem
        simp [hgy]
    have hint_diff : Integrable (fun y : E n =>
        ‖g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))‖) := by
      have heq_f : (fun y : E n => g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))) =
          fun y => (g y • f x₀ - g y • f (x₀ - y)) + (g y • f x₀ - g y • f (x₀ + y)) := by
        ext y; rw [← smul_sub, ← smul_sub, ← smul_add, two_smul ℝ]; congr 1; abel
      have h12 : Integrable (fun y : E n => g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))) := by
        rw [heq_f]
        exact (hint_gc.sub hint_gf).add (hint_gc.sub hint_gf_add)
      exact h12.norm
    calc (2 : ℝ)⁻¹ * ‖∫ y : E n, g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))‖
        ≤ (2 : ℝ)⁻¹ * ∫ y : E n, ‖g y • ((2 : ℝ) • f x₀ - f (x₀ - y) - f (x₀ + y))‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * ∫ y : E n, (2 * M * ℓ ^ 2) * g y :=
          mul_le_mul_of_nonneg_left (integral_mono hint_diff (hint_g.const_mul _) hpt) (by positivity)
      _ = (2 : ℝ)⁻¹ * ((2 * M * ℓ ^ 2) * ∫ y : E n, g y) := by rw [integral_const_mul]
      _ = M * ℓ ^ 2 := by rw [hg_int, mul_one]; ring
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (fun x => f x -
          convolution g f (ContinuousLinearMap.lsmul ℝ ℝ (E := E')) volume x) =
        fun x => fderiv ℝ f x -
          convolution g (fderiv ℝ f) (ContinuousLinearMap.lsmul ℝ ℝ (E := E n →L[ℝ] E')) volume x := by
      funext x
      have hf1 : HasFDerivAt f (fderiv ℝ f x) x :=
        (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hf2 := hcf.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ (E := E'))
        (hg_cont.locallyIntegrable (μ := volume)) (hf.of_le (by simp)) x
      have hfd_sub := (hf1.sub hf2).fderiv
      rw [lsmul_precompR_eq] at hfd_sub
      exact hfd_sub
    rw [hfd]
    have hstep := ih (hcf.fderiv (𝕜 := ℝ)) (hf.fderiv_right (m := ∞) (by simp))
    simpa only [norm_iteratedFDeriv_fderiv, Nat.succ_add] using hstep

lemma conv_rescale_comm {f g : E n → ℝ} (x : E n) :
    convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) volume x =
      convolution g f (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip =
      ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) :=
    ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => mul_comm b a
  rw [← convolution_flip, hflip]

end ConvDeriv

section HolderHelpers

variable {n : ℕ}

lemma dist_le_holderNorm_toReal {a : ℝ≥0} {v : E n → ℝ}
    (hv : holderNorm a v ≠ ⊤) (x y : E n) :
    ‖v x - v y‖ ≤ (holderNorm a v).toReal * ‖x - y‖ ^ (a : ℝ) := by
  have heh_ne : eHolderNorm a v ≠ ⊤ := by
    intro htop
    apply hv
    simp [holderNorm, htop]
  have hdirect : edist (v x) (v y) ≤ holderNorm a v * edist x y ^ (a : ℝ) := by
    have hle_e : eHolderNorm a v ≤ holderNorm a v := le_add_self
    have hstep : edist (v x) (v y) ≤ eHolderNorm a v * edist x y ^ (a : ℝ) := by
      by_cases hxy : edist x y ^ (a : ℝ) = 0
      · obtain ⟨C, hC⟩ := eHolderNorm_ne_top.mp heh_ne
        have h0 := hC x y
        rw [hxy, mul_zero, nonpos_iff_eq_zero] at h0
        simp [h0]
      · have hne_top : edist x y ^ (a : ℝ) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg a.coe_nonneg (edist_ne_top x y)
        rw [← ENNReal.div_le_iff hxy hne_top, eHolderNorm]
        refine le_iInf fun C => le_iInf fun hC => ?_
        rw [ENNReal.div_le_iff hxy hne_top]
        exact hC x y
    exact hstep.trans (mul_le_mul_of_nonneg_right hle_e bot_le)
  rw [← dist_eq_norm]
  have hmul_ne : holderNorm a v * edist x y ^ (a : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hv (ENNReal.rpow_ne_top_of_nonneg a.coe_nonneg (edist_ne_top x y))
  have hed1 : dist (v x) (v y) = (edist (v x) (v y)).toReal := by
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hed2 : (edist x y).toReal = ‖x - y‖ := by
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]
  rw [hed1]
  calc (edist (v x) (v y)).toReal
      ≤ (holderNorm a v * edist x y ^ (a : ℝ)).toReal :=
        ENNReal.toReal_mono hmul_ne hdirect
    _ = (holderNorm a v).toReal * (edist x y ^ (a : ℝ)).toReal :=
        ENNReal.toReal_mul
    _ = (holderNorm a v).toReal * ‖x - y‖ ^ (a : ℝ) := by
        rw [← ENNReal.toReal_rpow, hed2]

lemma norm_le_holderNorm_toReal {a : ℝ≥0} {v : E n → ℝ}
    (hv : holderNorm a v ≠ ⊤) (x : E n) :
    ‖v x‖ ≤ (holderNorm a v).toReal := by
  have hle : ‖v x‖ₑ ≤ holderNorm a v :=
    (le_iSup (fun y => ‖v y‖ₑ) x).trans le_self_add
  have := ENNReal.toReal_mono hv hle
  simpa using this

lemma continuous_of_holderNorm_ne_top {a : ℝ≥0} (ha : 0 < a) {v : E n → ℝ}
    (hv : holderNorm a v ≠ ⊤) : Continuous v := by
  have heh_ne : eHolderNorm a v ≠ ⊤ := by
    intro htop; apply hv; simp [holderNorm, htop]
  obtain ⟨C, hC⟩ := eHolderNorm_ne_top.mp heh_ne
  exact hC.continuous ha

end HolderHelpers

section ManifoldProof

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  {ι : Type} (e : ι → OpenPartialHomeomorph M (E n))
  (ψ : SmoothPartitionOfUnity ι (𝓡 n) M)

lemma contDiffOn_transition [IsManifold (𝓡 n) ∞ M]
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i j : ι) :
    ContDiffOn ℝ ∞ ((e i) ∘ (e j).symm) ((e j).target ∩ (e j).symm ⁻¹' (e i).source) := by
  have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e i) (e i).source :=
    contMDiffOn_of_mem_maximalAtlas (he i)
  have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e j).symm (e j).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (he j)
  have hcomp : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ((e i) ∘ (e j).symm)
      ((e j).target ∩ (e j).symm ⁻¹' (e i).source) :=
    h1.comp (h2.mono inter_subset_left) inter_subset_right
  exact hcomp.contDiffOn

lemma contDiff_inChart_psi [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hψ : ψ.IsSubordinate (fun i => (e i).source)) (i : ι) :
    ContDiff ℝ ∞ (inChart (e i) (ψ i)) := by
  have hK : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
  have hKsub : tsupport (ψ i) ⊆ (e i).source := hψ i
  have heK : IsCompact ((e i) '' tsupport (ψ i)) :=
    hK.image_of_continuousOn ((e i).continuousOn.mono hKsub)
  have hmd : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ((ψ i) ∘ (e i).symm) (e i).target :=
    (ψ i).contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he i))
  have hcd : ContDiffOn ℝ ∞ ((ψ i) ∘ (e i).symm) (e i).target := hmd.contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (e i).target
  · have hmem : (e i).target ∈ 𝓝 x := (e i).open_target.mem_nhds hx
    refine (hcd.contDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    simp [inChart, indicator_of_mem hy]
  · have hxK : x ∉ (e i) '' tsupport (ψ i) := by
      rintro ⟨p, hp, rfl⟩
      exact hx ((e i).map_source (hKsub hp))
    have hmem : ((e i) '' tsupport (ψ i))ᶜ ∈ 𝓝 x :=
      heK.isClosed.isOpen_compl.mem_nhds hxK
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    by_cases hyt : y ∈ (e i).target
    · simp only [inChart, indicator_of_mem hyt, Function.comp_apply]
      by_contra hne
      apply hy
      exact ⟨(e i).symm y, subset_closure hne, (e i).right_inv hyt⟩
    · simp [inChart, indicator_of_notMem hyt]

lemma hasCompactSupport_inChart_psi [CompactSpace M]
    (hψ : ψ.IsSubordinate (fun i => (e i).source)) (i : ι) :
    HasCompactSupport (inChart (e i) (ψ i)) := by
  have hK : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
  have hKsub : tsupport (ψ i) ⊆ (e i).source := hψ i
  have heK : IsCompact ((e i) '' tsupport (ψ i)) :=
    hK.image_of_continuousOn ((e i).continuousOn.mono hKsub)
  refine HasCompactSupport.of_support_subset_isCompact heK ?_
  intro x hx
  rw [Function.mem_support, inChart] at hx
  by_cases hxt : x ∈ (e i).target
  · rw [indicator_of_mem hxt, Function.comp_apply] at hx
    exact ⟨(e i).symm x, subset_closure hx, (e i).right_inv hxt⟩
  · simp [indicator_of_notMem hxt] at hx

lemma tsupport_localPiece_subset [CompactSpace M]
    (hψ : ψ.IsSubordinate (fun i => (e i).source)) (i : ι) (u : M → ℝ) :
    tsupport (localPiece e ψ i u) ⊆ (e i) '' tsupport (ψ i) := by
  have hK : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
  have hKsub : tsupport (ψ i) ⊆ (e i).source := hψ i
  have heK : IsCompact ((e i) '' tsupport (ψ i)) :=
    hK.image_of_continuousOn ((e i).continuousOn.mono hKsub)
  refine closure_minimal ?_ heK.isClosed
  intro x hx
  rw [Function.mem_support, localPiece, inChart] at hx
  by_cases hxt : x ∈ (e i).target
  · rw [indicator_of_mem hxt, Function.comp_apply] at hx
    exact ⟨(e i).symm x, subset_closure (left_ne_zero_of_mul hx), (e i).right_inv hxt⟩
  · simp [indicator_of_notMem hxt] at hx

lemma ofChart_localPiece_eq
    (hψ : ψ.IsSubordinate (fun i => (e i).source)) (i : ι) (u : M → ℝ) (p : M) :
    ofChart (e i) (localPiece e ψ i u) p = ψ i p * u p := by
  by_cases hp : p ∈ (e i).source
  · simp [ofChart, localPiece, inChart, indicator_of_mem hp,
      indicator_of_mem ((e i).map_source hp), (e i).left_inv hp]
  · simp only [ofChart, indicator_of_notMem hp]
    have h0 : ψ i p = 0 := by
      by_contra hne
      exact hp (hψ i (subset_closure hne))
    simp [h0]

lemma sum_ofChart_localPiece [Fintype ι]
    (hψ : ψ.IsSubordinate (fun i => (e i).source)) (u : M → ℝ) (p : M) :
    ∑ i, ofChart (e i) (localPiece e ψ i u) p = u p := by
  simp_rw [ofChart_localPiece_eq e ψ hψ, ← Finset.sum_mul]
  have hsum : ∑ i, ψ i p = 1 := by
    simpa [finsum_eq_sum_of_fintype] using ψ.sum_eq_one (mem_univ p)
  rw [hsum, one_mul]

lemma localPiece_add (i : ι) (u v : M → ℝ) (x : E n) :
    localPiece e ψ i (fun p => u p + v p) x = localPiece e ψ i u x + localPiece e ψ i v x := by
  by_cases hx : x ∈ (e i).target
  · simp [localPiece, inChart, indicator_of_mem hx, mul_add]
  · simp [localPiece, inChart, indicator_of_notMem hx]

lemma localPiece_const_mul (i : ι) (c : ℝ) (u : M → ℝ) (x : E n) :
    localPiece e ψ i (fun p => c * u p) x = c * localPiece e ψ i u x := by
  by_cases hx : x ∈ (e i).target
  · simp [localPiece, inChart, indicator_of_mem hx]; ring
  · simp [localPiece, inChart, indicator_of_notMem hx]

lemma mollify_add [Fintype ι] {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u v : M → ℝ}
    (hu : ∀ i, LocallyIntegrable (localPiece e ψ i u) volume)
    (hv : ∀ i, LocallyIntegrable (localPiece e ψ i v) volume) (p : M) :
    mollify e ψ φ ℓ (fun q => u q + v q) p = mollify e ψ φ ℓ u p + mollify e ψ φ ℓ v p := by
  unfold mollify
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : p ∈ (e i).source
  · simp only [ofChart, indicator_of_mem hp, Function.comp_apply]
    have hfun : localPiece e ψ i (fun q => u q + v q) =
        localPiece e ψ i u + localPiece e ψ i v := funext (localPiece_add e ψ i u v)
    rw [hfun]
    have hcg := hasCompactSupport_rescale hφ hℓ
    have hcont := (rescale_contDiff hφ ℓ).continuous
    exact (hcg.convolutionExists_right _ (hu i) hcont _).add_distrib
      (hcg.convolutionExists_right _ (hv i) hcont _)
  · simp [ofChart, indicator_of_notMem hp]

lemma mollify_const_mul [Fintype ι] {φ : E n → ℝ} {ℓ : ℝ} (c : ℝ) (u : M → ℝ) (p : M) :
    mollify e ψ φ ℓ (fun q => c * u q) p = c * mollify e ψ φ ℓ u p := by
  unfold mollify
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : p ∈ (e i).source
  · simp only [ofChart, indicator_of_mem hp, Function.comp_apply]
    have hfun : localPiece e ψ i (fun q => c * u q) =
        c • localPiece e ψ i u := by
      ext x; exact localPiece_const_mul e ψ i c u x
    rw [hfun]
    simpa [smul_eq_mul] using
      congr_fun (smul_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        (f := localPiece e ψ i u) (g := rescale φ ℓ) (y := c)) (e i p)
  · simp [ofChart, indicator_of_notMem hp]

lemma tsupport_conv_rescale_subset [CompactSpace M]
    (hψ : ψ.IsSubordinate (fun i => (e i).source))
    {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : ι) (u : M → ℝ) :
    tsupport (convolution (localPiece e ψ i u) (rescale φ ℓ)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆
      cthickening ℓ ((e i) '' tsupport (ψ i)) := by
  have h1 : Function.support (localPiece e ψ i u) + Function.support (rescale φ ℓ) ⊆
      cthickening ℓ ((e i) '' tsupport (ψ i)) := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ (e i) '' tsupport (ψ i) :=
      tsupport_localPiece_subset e ψ hψ i u (subset_closure ha)
    have hb' : b ∈ closedBall (0 : E n) ℓ :=
      tsupport_rescale_subset hφ hℓ (subset_closure hb)
    rw [mem_closedBall_zero_iff] at hb'
    have hdist : dist (a + b) a ≤ ℓ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hb'
    exact closedBall_subset_cthickening ha' ℓ (by simpa [mem_closedBall] using hdist)
  exact closure_minimal
    ((support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (f := localPiece e ψ i u) (g := rescale φ ℓ)).trans h1)
    isClosed_cthickening

lemma continuous_of_holderNormM_ne_top [CompactSpace M] [Fintype ι]
    (hψ : ψ.IsSubordinate (fun i => (e i).source))
    {a : ℝ≥0} (ha : 0 < a) {f : M → ℝ} (hf : holderNormM e ψ a f ≠ ⊤) :
    Continuous f := by
  have hsum : f = fun p => ∑ i, ofChart (e i) (localPiece e ψ i f) p :=
    funext fun p => (sum_ofChart_localPiece e ψ hψ f p).symm
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hfi : holderNorm a (localPiece e ψ i f) ≠ ⊤ := by
    intro htop
    apply hf
    unfold holderNormM
    exact ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, htop⟩
  have hcont : Continuous (localPiece e ψ i f) := continuous_of_holderNorm_ne_top ha hfi
  have hK : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
  have heK : IsCompact ((e i) '' tsupport (ψ i)) :=
    hK.image_of_continuousOn ((e i).continuousOn.mono (hψ i))
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ (e i).source
  · have hmem : (e i).source ∈ 𝓝 p := (e i).open_source.mem_nhds hp
    have hcont_at : ContinuousAt (localPiece e ψ i f ∘ e i) p :=
      hcont.continuousAt.comp ((e i).continuousOn.continuousAt hmem)
    refine hcont_at.congr ?_
    filter_upwards [hmem] with q hq
    simp [ofChart, indicator_of_mem hq]
  · have hpK : p ∉ tsupport (ψ i) := fun h => hp (hψ i h)
    have hmem : (tsupport (ψ i))ᶜ ∈ 𝓝 p := (isClosed_tsupport _).isOpen_compl.mem_nhds hpK
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hmem] with q hq
    have h0 : ψ i q = 0 := by
      by_contra hne; exact hq (subset_closure hne)
    simp [ofChart_localPiece_eq e ψ hψ i f q, h0]

lemma norm_le_holderNormM_toReal [Fintype ι]
    (hψ : ψ.IsSubordinate (fun i => (e i).source))
    {a : ℝ≥0} {f : M → ℝ} (hf : holderNormM e ψ a f ≠ ⊤) (p : M) :
    ‖f p‖ ≤ (holderNormM e ψ a f).toReal := by
  have hfi : ∀ i, holderNorm a (localPiece e ψ i f) ≠ ⊤ := fun i htop =>
    hf (ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, htop⟩)
  calc ‖f p‖ = ‖∑ i, ofChart (e i) (localPiece e ψ i f) p‖ := by
        rw [sum_ofChart_localPiece e ψ hψ]
    _ ≤ ∑ i, ‖ofChart (e i) (localPiece e ψ i f) p‖ := norm_sum_le _ _
    _ ≤ ∑ i, (holderNorm a (localPiece e ψ i f)).toReal := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hp : p ∈ (e i).source
        · simp only [ofChart, indicator_of_mem hp, Function.comp_apply]
          exact norm_le_holderNorm_toReal (hfi i) (e i p)
        · simp [ofChart, indicator_of_notMem hp]
    _ = (holderNormM e ψ a f).toReal := by
        unfold holderNormM
        rw [ENNReal.toReal_sum (fun i _ => hfi i)]

lemma localPiece_locallyIntegrable_of_continuous [CompactSpace M]
    (hψ : ψ.IsSubordinate (fun i => (e i).source))
    {u : M → ℝ} (hu : Continuous u) (i : ι) :
    LocallyIntegrable (localPiece e ψ i u) volume := by
  have hK : IsCompact (tsupport (ψ i)) := (isClosed_tsupport _).isCompact
  have heK : IsCompact ((e i) '' tsupport (ψ i)) :=
    hK.image_of_continuousOn ((e i).continuousOn.mono (hψ i))
  have hcont : Continuous (localPiece e ψ i u) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (e i).target
    · have hmem : (e i).target ∈ 𝓝 x := (e i).open_target.mem_nhds hx
      have hc1 : ContinuousAt (fun y => ψ i ((e i).symm y) * u ((e i).symm y)) x :=
        ((ψ i).contMDiff.continuous.continuousAt.comp ((e i).symm.continuousOn.continuousAt hmem)).mul
          (hu.continuousAt.comp ((e i).symm.continuousOn.continuousAt hmem))
      refine hc1.congr ?_
      filter_upwards [hmem] with y hy
      simp [localPiece, inChart, indicator_of_mem hy]
    · have hxK : x ∉ (e i) '' tsupport (ψ i) := by
        rintro ⟨p, hp, rfl⟩
        exact hx ((e i).map_source (hψ i hp))
      have hmem : ((e i) '' tsupport (ψ i))ᶜ ∈ 𝓝 x :=
        heK.isClosed.isOpen_compl.mem_nhds hxK
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hmem] with y hy
      by_cases hyt : y ∈ (e i).target
      · simp only [localPiece, inChart, indicator_of_mem hyt, Function.comp_apply]
        have h0 : ψ i ((e i).symm y) = 0 := by
          by_contra hne
          exact hy ⟨(e i).symm y, subset_closure hne, (e i).right_inv hyt⟩
        simp [h0]
      · simp [localPiece, inChart, indicator_of_notMem hyt]
  exact hcont.locallyIntegrable

end ManifoldProof

section MainTheorem

open Manifold

private lemma rpow_le_rpow_of_le_one {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {p q : ℝ} (hpq : q ≤ p) : ℓ ^ p ≤ ℓ ^ q :=
  Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1 hpq

lemma norm_iteratedFDeriv_inChart_psi_sub_conv_le
    {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
    {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph M (E n))
    (ψ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hψ : ψ.IsSubordinate (fun i => (e i).source))
    {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : ι) (s : ℕ) (x : E n) {Mψ : ℝ}
    (hMψ : ∀ z : E n, ‖iteratedFDeriv ℝ (s + 2) (inChart (e i) (ψ i)) z‖ ≤ Mψ) :
    ‖iteratedFDeriv ℝ s
      (fun y => inChart (e i) (ψ i) y -
        convolution (inChart (e i) (ψ i)) (rescale φ ℓ)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume y) x‖ ≤ Mψ * ℓ ^ 2 := by
  have hcomm : (fun y => inChart (e i) (ψ i) y -
        convolution (inChart (e i) (ψ i)) (rescale φ ℓ)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume y) =
      (fun y => inChart (e i) (ψ i) y -
        convolution (rescale φ ℓ) (inChart (e i) (ψ i))
          (ContinuousLinearMap.lsmul ℝ ℝ) volume y) := by
    ext y; rw [conv_rescale_comm]
  rw [hcomm]
  have hle1 := norm_iteratedFDeriv_sub_conv_le
    (hasCompactSupport_inChart_psi e ψ hψ i)
    (contDiff_inChart_psi e ψ he hψ i)
    (hasCompactSupport_rescale hφ hℓ)
    (rescale_contDiff hφ ℓ).continuous
    (rescale_nonneg hφ hℓ)
    (rescale_even hφ ℓ)
    hℓ.le
    (tsupport_rescale_subset hφ hℓ)
    (integral_rescale hφ hℓ)
    s x
  have hsup_le : (⨆ z : E n, ‖iteratedFDeriv ℝ (s + 2) (inChart (e i) (ψ i)) z‖) ≤ Mψ :=
    ciSup_le hMψ
  exact hle1.trans (mul_le_mul_of_nonneg_right hsup_le (sq_nonneg ℓ))

lemma norm_iteratedFDeriv_rescale_le {n : ℕ} {φ : E n → ℝ} (hφ : IsStandardMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) (x : E n) :
    ‖iteratedFDeriv ℝ k (rescale φ ℓ) x‖ ≤
      (ℓ ^ n)⁻¹ * (ℓ ^ k)⁻¹ * ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖ := by
  let S : E n →L[ℝ] E n := ℓ⁻¹ • ContinuousLinearMap.id ℝ (E n)
  have hS_norm : ‖S‖ ≤ ℓ⁻¹ := by
    calc ‖S‖ = ‖ℓ⁻¹‖ * ‖ContinuousLinearMap.id ℝ (E n)‖ := norm_smul _ _
      _ ≤ ℓ⁻¹ * 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_pos.mpr hℓ).le
      _ = ℓ⁻¹ := mul_one _
  have hreq : rescale φ ℓ = (ℓ ^ n)⁻¹ • (φ ∘ S) := by
    ext y; simp [rescale, S, smul_eq_mul]
  rw [hreq, iteratedFDeriv_const_smul_apply
    ((hφ.1.comp S.contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hℓ n))]
  rw [S.iteratedFDeriv_comp_right hφ.1 x (WithTop.coe_le_coe.mpr le_top)]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k φ (S x)) (fun _ : Fin k => S)
  have hprod : ∏ _ : Fin k, ‖S‖ ≤ (ℓ ^ k)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg S) hS_norm k
  calc (ℓ ^ n)⁻¹ * ‖(iteratedFDeriv ℝ k φ (S x)).compContinuousLinearMap fun _ => S‖
      ≤ (ℓ ^ n)⁻¹ * (‖iteratedFDeriv ℝ k φ (S x)‖ * ∏ _ : Fin k, ‖S‖) :=
        mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr (pow_nonneg hℓ.le n))
    _ ≤ (ℓ ^ n)⁻¹ * (‖iteratedFDeriv ℝ k φ (S x)‖ * (ℓ ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
          (inv_nonneg.mpr (pow_nonneg hℓ.le n))
    _ = (ℓ ^ n)⁻¹ * (ℓ ^ k)⁻¹ * ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖ := by
        simp [S]; ring

set_option maxHeartbeats 800000 in
lemma integral_norm_iteratedFDeriv_rescale_le {n : ℕ} {φ : E n → ℝ} (hφ : IsStandardMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    ∫ x : E n, ‖iteratedFDeriv ℝ k (rescale φ ℓ) x‖ ≤
      (ℓ ^ k)⁻¹ * ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖ := by
  have h_int_lhs : Integrable (fun x : E n => ‖iteratedFDeriv ℝ k (rescale φ ℓ) x‖) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((rescale_contDiff hφ ℓ).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    · exact ((hasCompactSupport_rescale hφ hℓ).iteratedFDeriv (𝕜 := ℝ) k).norm
  have h_int_rhs : Integrable (fun x : E n => ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖) := by
    have hcont : Continuous (fun z : E n => ‖iteratedFDeriv ℝ k φ z‖) :=
      (hφ.1.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    have hcs' : HasCompactSupport (fun x : E n => ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ℓ) ?_
      intro x hx
      rw [Function.mem_support, norm_ne_zero_iff] at hx
      have hmem : ℓ⁻¹ • x ∈ closedBall (0 : E n) 1 :=
        hφ.2.2.2.1 (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := φ) k (subset_closure hx))
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ)] at hmem
      rw [mem_closedBall_zero_iff]
      have := mul_le_mul_of_nonneg_left hmem hℓ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul, mul_one] at this
    have hcont' : Continuous (fun x : E n => ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖) :=
      hcont.comp (continuous_const_smul ℓ⁻¹)
    exact hcont'.integrable_of_hasCompactSupport hcs'
  calc ∫ x : E n, ‖iteratedFDeriv ℝ k (rescale φ ℓ) x‖
      ≤ ∫ x : E n, (ℓ ^ n)⁻¹ * (ℓ ^ k)⁻¹ * ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖ := by
        refine integral_mono h_int_lhs (h_int_rhs.const_mul _) (norm_iteratedFDeriv_rescale_le hφ hℓ k)
    _ = (ℓ ^ n)⁻¹ * (ℓ ^ k)⁻¹ * ∫ x : E n, ‖iteratedFDeriv ℝ k φ (ℓ⁻¹ • x)‖ :=
        integral_const_mul _ _
    _ = (ℓ ^ n)⁻¹ * (ℓ ^ k)⁻¹ * (ℓ ^ n * ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖) := by
        rw [Measure.integral_comp_inv_smul_of_nonneg volume
          (fun z => ‖iteratedFDeriv ℝ k φ z‖) hℓ.le, finrank_euclideanSpace_fin, smul_eq_mul]
    _ = (ℓ ^ k)⁻¹ * ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖ := by
        have hne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.ne'
        field_simp [hne]

lemma norm_iteratedFDeriv_conv_rescale_le {n : ℕ}
    {φ : E n → ℝ} (hφ : IsStandardMollifier φ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {f : E n → ℝ} (hf : LocallyIntegrable f volume)
    (k : ℕ) (x₀ : E n) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ t : E n, ‖x₀ - t‖ ≤ ℓ → ‖f t‖ ≤ B) :
    ‖iteratedFDeriv ℝ k
      (convolution f (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume) x₀‖ ≤
      B * (ℓ ^ k)⁻¹ * ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖ := by
  have h1 := norm_iteratedFDeriv_convolution_right_le
    (hasCompactSupport_rescale hφ hℓ) hf (rescale_contDiff hφ ℓ) k x₀
  have hsupp : tsupport (iteratedFDeriv ℝ k (rescale φ ℓ)) ⊆ closedBall 0 ℓ :=
    (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := rescale φ ℓ) k).trans
      (tsupport_rescale_subset hφ hℓ)
  have hpt : ∀ t : E n, ‖f t‖ * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖ ≤
      B * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖ := by
    intro t
    by_cases ht : ‖x₀ - t‖ ≤ ℓ
    · exact mul_le_mul_of_nonneg_right (hfb t ht) (norm_nonneg _)
    · have hzero : iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t) = 0 := by
        by_contra hne
        have hmem : x₀ - t ∈ closedBall (0 : E n) ℓ := hsupp (subset_closure hne)
        rw [mem_closedBall_zero_iff] at hmem
        exact ht hmem
      simp [hzero]
  have hint1 : Integrable (fun t : E n => ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖) := by
    have hcont : Continuous (fun t : E n => ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖) :=
      (((rescale_contDiff hφ ℓ).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp
        (continuous_const.sub continuous_id)).norm
    have hcs : HasCompactSupport (fun t : E n => ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ℓ) ?_
      intro t ht
      rw [Function.mem_support, norm_ne_zero_iff] at ht
      have hmem : x₀ - t ∈ closedBall (0 : E n) ℓ := hsupp (subset_closure ht)
      rw [mem_closedBall_zero_iff] at hmem
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hmem
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_r : Integrable (fun t : E n => B * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖) :=
    hint1.const_mul B
  have hint_l : Integrable (fun t : E n => ‖f t‖ * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖) := by
    refine hint_r.mono (hf.aestronglyMeasurable.norm.mul hint1.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))]
    exact hpt t
  calc ‖iteratedFDeriv ℝ k
        (convolution f (rescale φ ℓ) (ContinuousLinearMap.lsmul ℝ ℝ) volume) x₀‖
      ≤ ∫ t : E n, ‖f t‖ * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖ := h1
    _ ≤ ∫ t : E n, B * ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖ :=
        integral_mono hint_l hint_r hpt
    _ = B * ∫ t : E n, ‖iteratedFDeriv ℝ k (rescale φ ℓ) (x₀ - t)‖ := integral_const_mul _ _
    _ = B * ∫ y : E n, ‖iteratedFDeriv ℝ k (rescale φ ℓ) y‖ := by
        rw [integral_sub_left_eq_self (fun y => ‖iteratedFDeriv ℝ k (rescale φ ℓ) y‖) volume x₀]
    _ ≤ B * ((ℓ ^ k)⁻¹ * ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_iteratedFDeriv_rescale_le hφ hℓ k) hB
    _ = B * (ℓ ^ k)⁻¹ * ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖ := by ring

set_option maxHeartbeats 1600000 in
lemma main_proof : type_of% @OMA.S_mo_101134.main := by
  intro n M _ _ _ _ _ ι _ e ψ he hψ φ hφ a ha0 ha1 r
  -- Step 1: Compactness and atlas geometry
  let K : ι → Set M := fun i => tsupport (ψ i)
  let eK : ι → Set (E n) := fun i => (e i) '' K i
  have hK_compact : ∀ i, IsCompact (K i) := fun i => (isClosed_tsupport _).isCompact
  have heK_compact : ∀ i, IsCompact (eK i) := fun i =>
    (hK_compact i).image_of_continuousOn ((e i).continuousOn.mono (hψ i))
  have heK_sub : ∀ i, eK i ⊆ (e i).target := by
    intro i x ⟨p, hp, hpx⟩
    rw [← hpx]
    exact (e i).map_source (hψ i hp)
  -- Find δ₁ ∈ (0, 1] such that cthickening δ₁ (eK i) ⊆ (e i).target for all i
  have hδ₁_ex : ∀ i, ∃ δ > 0, cthickening δ (eK i) ⊆ (e i).target := fun i =>
    (heK_compact i).exists_cthickening_subset_open (e i).open_target (heK_sub i)
  choose δ₁_fn hδ₁_pos hδ₁_sub using hδ₁_ex
  let δ₁ : ℝ := min 1 (Finset.univ.inf' ⟨(), Finset.mem_univ ()⟩
    (fun _ : Unit => 1) ⊓ 1)
  -- Use Finset.inf' over ι if nonempty, else 1
  have hδ₁_glob : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ i, cthickening δ₁ (eK i) ⊆ (e i).target := by
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      let S : Finset ι := Finset.univ
      have hSne : S.Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      let d := min 1 (S.inf' hSne δ₁_fn)
      refine ⟨d, lt_min zero_lt_one ?_, min_le_left _ _, fun i => ?_⟩
      · rw [Finset.lt_inf'_iff]; intro i _; exact hδ₁_pos i
      · exact (cthickening_mono (le_trans (min_le_right _ _)
          (Finset.inf'_le δ₁_fn (Finset.mem_univ i))) (eK i)).trans (hδ₁_sub i)
    · refine ⟨1, zero_lt_one, le_rfl, fun i => (hι ⟨i⟩).elim⟩
  obtain ⟨δ₁, hδ₁_gt, hδ₁_le1, hL_sub⟩ := hδ₁_glob
  let L : ι → Set (E n) := fun i => cthickening δ₁ (eK i)
  have hL_compact : ∀ i, IsCompact (L i) := fun i => (heK_compact i).cthickening
  -- Define S_{ij} = L i ∩ (e i).symm ⁻¹' K j ⊆ O_{ji} = (e i).target ∩ (e i).symm ⁻¹' (e j).source
  let O : ι → ι → Set (E n) := fun j i => (e i).target ∩ (e i).symm ⁻¹' (e j).source
  have hO_open : ∀ j i, IsOpen (O j i) := fun j i =>
    (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target (e j).open_source
  let S : ι → ι → Set (E n) := fun i j => L i ∩ (e i).symm ⁻¹' K j
  have hS_compact : ∀ i j, IsCompact (S i j) := by
    intro i j
    have hclosed : IsClosed (L i ∩ (e i).symm ⁻¹' K j) := by
      have hpre : ContinuousOn (e i).symm (L i) := (e i).symm.continuousOn.mono (hL_sub i)
      exact hpre.preimage_isClosed_of_isClosed (hL_compact i).isClosed (isClosed_tsupport _)
    exact (hL_compact i).of_isClosed_subset hclosed inter_subset_left
  have hS_sub : ∀ i j, S i j ⊆ O j i := by
    intro i j x ⟨hxL, hxK⟩
    exact ⟨hL_sub i hxL, hψ j hxK⟩
  have hδ₂_ex : ∀ p : ι × ι, ∃ δ > 0, cthickening δ (S p.1 p.2) ⊆ O p.2 p.1 := fun p =>
    (hS_compact p.1 p.2).exists_cthickening_subset_open (hO_open p.2 p.1) (hS_sub p.1 p.2)
  choose δ₂_fn hδ₂_pos hδ₂_sub using hδ₂_ex
  have hδ₂_glob : ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ i j, cthickening δ₂ (S i j) ⊆ O j i := by
    by_cases hι : Nonempty (ι × ι)
    · obtain ⟨p₀⟩ := hι
      let U : Finset (ι × ι) := Finset.univ
      have hUne : U.Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
      refine ⟨U.inf' hUne δ₂_fn, ?_, fun i j => ?_⟩
      · rw [Finset.lt_inf'_iff]; intro p _; exact hδ₂_pos p
      · exact (cthickening_mono (Finset.inf'_le δ₂_fn (Finset.mem_univ (i, j))) _).trans
          (hδ₂_sub (i, j))
    · refine ⟨1, zero_lt_one, fun i j => (hι ⟨(i, j)⟩).elim⟩
  obtain ⟨δ₂, hδ₂_gt, hδ₂_sub_all⟩ := hδ₂_glob
  let ℓ₀ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hℓ₀_pos : 0 < ℓ₀ := lt_min (half_pos hδ₁_gt) (half_pos hδ₂_gt)
  have h2ℓ₀_le_δ₁ : 2 * ℓ₀ ≤ δ₁ := by linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
  have hℓ₀_le_δ₂ : ℓ₀ ≤ δ₂ := by linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]
  have hℓ₀_le_one : ℓ₀ ≤ 1 := by linarith [h2ℓ₀_le_δ₁, hδ₁_le1]
  -- Step 2: Uniform constants depending only on e, ψ, φ, a, r, ℓ₀
  -- 2a: Lipschitz constant C_lip ≥ 1 for transition maps τ_{ji} = e j ∘ (e i).symm on cthickening δ₂ (S i j)
  have hClip_ex : ∃ C_lip : ℝ, 1 ≤ C_lip ∧ ∀ i j, ∀ z ∈ cthickening δ₂ (S i j),
      ‖fderiv ℝ ((e j) ∘ (e i).symm) z‖ ≤ C_lip := by
    have hbd_each : ∀ p : ι × ι, ∃ C : ℝ, ∀ z ∈ cthickening δ₂ (S p.1 p.2),
        ‖fderiv ℝ ((e p.2) ∘ (e p.1).symm) z‖ ≤ C := by
      intro ⟨i, j⟩
      have hcd := contDiffOn_transition e he j i
      have hcont : ContinuousOn (fun z => ‖fderiv ℝ ((e j) ∘ (e i).symm) z‖)
          (cthickening δ₂ (S i j)) := by
        have h1 : ContinuousOn (fun z => ‖fderivWithin ℝ ((e j) ∘ (e i).symm) (O j i) z‖)
            (O j i) :=
          (hcd.continuousOn_fderivWithin (hO_open j i).uniqueDiffOn (by simp)).norm
        refine (h1.mono (hδ₂_sub_all i j)).congr fun z hz => ?_
        simp only [fderivWithin_of_isOpen (hO_open j i) (hδ₂_sub_all i j hz)]
      have hcomp : IsCompact (cthickening δ₂ (S i j)) := (hS_compact i j).cthickening
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
      exact ⟨C, fun z hz => le_trans (le_abs_self _) (hC z hz)⟩
    choose C_fn hC_fn using hbd_each
    refine ⟨max 1 (∑ p : ι × ι, max 0 (C_fn p)), le_max_left _ _, fun i j z hz => ?_⟩
    calc ‖fderiv ℝ ((e j) ∘ (e i).symm) z‖
        ≤ C_fn (i, j) := hC_fn (i, j) z hz
      _ ≤ max 0 (C_fn (i, j)) := le_max_right _ _
      _ ≤ ∑ p : ι × ι, max 0 (C_fn p) :=
          Finset.single_le_sum (fun p _ => le_max_left 0 (C_fn p)) (Finset.mem_univ (i, j))
      _ ≤ max 1 (∑ p : ι × ι, max 0 (C_fn p)) := le_max_right _ _
  obtain ⟨C_lip, hClip_ge1, hClip_bd⟩ := hClip_ex
  have hClip_pos : 0 < C_lip := lt_of_lt_of_le zero_lt_one hClip_ge1
  -- 2b: Bound D ≥ 1 on derivatives of order 1..r of τ_{ij} = (e i) ∘ (e j).symm on W_{ij}
  let P_set : ι → Set M := fun i => (e i).symm '' cthickening ℓ₀ (eK i)
  have hP_compact : ∀ i, IsCompact (P_set i) := fun i =>
    (heK_compact i).cthickening.image_of_continuousOn
      ((e i).symm.continuousOn.mono
        ((cthickening_mono (by linarith) (eK i)).trans (hL_sub i)))
  let W : ι → ι → Set (E n) := fun i j => (e j) '' (K j ∩ P_set i)
  have hW_compact : ∀ i j, IsCompact (W i j) := by
    intro i j
    have hKP : IsCompact (K j ∩ P_set i) := (hK_compact j).inter_right (hP_compact i).isClosed
    exact hKP.image_of_continuousOn ((e j).continuousOn.mono (inter_subset_left.trans (hψ j)))
  have hW_sub : ∀ i j, W i j ⊆ O i j := by
    rintro i j x ⟨p, ⟨hpK, hpP⟩, rfl⟩
    refine ⟨(e j).map_source (hψ j hpK), ?_⟩
    rw [mem_preimage, (e j).left_inv (hψ j hpK)]
    rcases hpP with ⟨y, hy, rfl⟩
    have hy_t : y ∈ (e i).target :=
      hL_sub i (cthickening_mono (by linarith) (eK i) hy)
    exact (e i).map_target hy_t
  have hD_ex : ∃ D : ℝ, 1 ≤ D ∧ ∀ i j, ∀ m ≤ r, ∀ x ∈ W i j,
      ‖iteratedFDerivWithin ℝ m ((e i) ∘ (e j).symm) (O i j) x‖ ≤ D := by
    have hbd_each : ∀ q : (ι × ι) × Fin (r + 1), ∃ C : ℝ, ∀ x ∈ W q.1.1 q.1.2,
        ‖iteratedFDerivWithin ℝ q.2 ((e q.1.1) ∘ (e q.1.2).symm) (O q.1.1 q.1.2) x‖ ≤ C := by
      intro ⟨⟨i, j⟩, m⟩
      have hcd := contDiffOn_transition e he i j
      have hcont : ContinuousOn
          (fun x => ‖iteratedFDerivWithin ℝ m ((e i) ∘ (e j).symm) (O i j) x‖) (W i j) :=
        ((hcd.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top)
          (hO_open i j).uniqueDiffOn).norm).mono (hW_sub i j)
      obtain ⟨C, hC⟩ := (hW_compact i j).exists_bound_of_continuousOn hcont
      exact ⟨C, fun x hx => le_trans (le_abs_self _) (hC x hx)⟩
    choose C_fn hC_fn using hbd_each
    refine ⟨max 1 (∑ q : (ι × ι) × Fin (r + 1), max 0 (C_fn q)), le_max_left _ _,
      fun i j m hm x hx => ?_⟩
    let q : (ι × ι) × Fin (r + 1) := ((i, j), ⟨m, Nat.lt_succ_of_le hm⟩)
    calc ‖iteratedFDerivWithin ℝ m ((e i) ∘ (e j).symm) (O i j) x‖
        ≤ C_fn q := hC_fn q x hx
      _ ≤ max 0 (C_fn q) := le_max_right _ _
      _ ≤ ∑ q', max 0 (C_fn q') :=
          Finset.single_le_sum (fun q' _ => le_max_left 0 (C_fn q')) (Finset.mem_univ q)
      _ ≤ max 1 (∑ q', max 0 (C_fn q')) := le_max_right _ _
  obtain ⟨D, hD_ge1, hD_bd⟩ := hD_ex
  have hD_pow : ∀ i j, ∀ m, 1 ≤ m → m ≤ r → ∀ x ∈ W i j,
      ‖iteratedFDerivWithin ℝ m ((e i) ∘ (e j).symm) (O i j) x‖ ≤ D ^ m := by
    intro i j m hm1 hmr x hx
    exact (hD_bd i j m hmr x hx).trans (le_self_pow₀ hD_ge1 (Nat.pos_iff_ne_zero.mp hm1))
  -- 2c: Bound M_ψ ≥ 1 on derivatives of order 0..(r+2) of inChart (e i) (ψ i)
  have hMψ_ex : ∃ Mψ : ℝ, 1 ≤ Mψ ∧ ∀ i, ∀ m ≤ r + 2, ∀ z : E n,
      ‖iteratedFDeriv ℝ m (inChart (e i) (ψ i)) z‖ ≤ Mψ := by
    have hbd_each : ∀ q : ι × Fin (r + 3), ∃ C : ℝ, ∀ z : E n,
        ‖iteratedFDeriv ℝ q.2 (inChart (e q.1) (ψ q.1)) z‖ ≤ C := by
      intro ⟨i, m⟩
      have hcd := contDiff_inChart_psi e ψ he hψ i
      have hcs := (hasCompactSupport_inChart_psi e ψ hψ i).iteratedFDeriv (𝕜 := ℝ) m
      exact (hcd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).bounded_above_of_compact_support hcs
    choose C_fn hC_fn using hbd_each
    refine ⟨max 1 (∑ q : ι × Fin (r + 3), max 0 (C_fn q)), le_max_left _ _,
      fun i m hm z => ?_⟩
    let q : ι × Fin (r + 3) := (i, ⟨m, Nat.lt_succ_of_le hm⟩)
    calc ‖iteratedFDeriv ℝ m (inChart (e i) (ψ i)) z‖
        ≤ C_fn q := hC_fn q z
      _ ≤ max 0 (C_fn q) := le_max_right _ _
      _ ≤ ∑ q', max 0 (C_fn q') :=
          Finset.single_le_sum (fun q' _ => le_max_left 0 (C_fn q')) (Finset.mem_univ q)
      _ ≤ max 1 (∑ q', max 0 (C_fn q')) := le_max_right _ _
  obtain ⟨Mψ, hMψ_ge1, hMψ_bd⟩ := hMψ_ex
  -- 2d: Bound M_φ ≥ 1 on ∫ ‖D^m φ‖ for m ≤ r
  let Mφ : ℝ := max 1 (∑ m : Fin (r + 1), ∫ z : E n, ‖iteratedFDeriv ℝ m φ z‖)
  have hMφ_ge1 : 1 ≤ Mφ := le_max_left _ _
  have hMφ_bd : ∀ m ≤ r, ∫ z : E n, ‖iteratedFDeriv ℝ m φ z‖ ≤ Mφ := by
    intro m hm
    let mf : Fin (r + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hnn : ∀ k : Fin (r + 1), 0 ≤ ∫ z : E n, ‖iteratedFDeriv ℝ k φ z‖ :=
      fun k => integral_nonneg fun z => norm_nonneg _
    exact (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ mf)).trans (le_max_right _ _)
  -- Step 3: Assemble the universal constant C
  let Nι : ℝ := (Fintype.card ι : ℝ)
  let K_comp : ℝ := (r.factorial : ℝ) * D ^ r
  have hKcomp_ge1 : 1 ≤ K_comp := by
    have hf1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hD1 : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD_ge1
    nlinarith
  let C_d : ℝ := Nι * K_comp * Mψ
  let C_h : ℝ := 1 + C_d
  let C_f : ℝ := Nι * K_comp * (C_lip ^ (a : ℝ) * Mφ)
  let C_fg : ℝ := Nι * K_comp * (C_lip ^ (2 * (a : ℝ)) * Mφ)
  have hCd_nn : 0 ≤ C_d := by positivity
  have hCh_nn : 0 ≤ C_h := by positivity
  have hCf_nn : 0 ≤ C_f := by positivity
  have hCfg_nn : 0 ≤ C_fg := by positivity
  let two_pow : ℝ := (2 : ℝ) ^ r
  have h2pow_nn : 0 ≤ two_pow := by positivity
  let C_u : ℝ :=
    two_pow * C_h * C_d +
    two_pow * C_d * C_f +
    two_pow * C_d * C_f +
    C_fg +
    two_pow * C_f * C_f
  have hCu_nn : 0 ≤ C_u := by positivity
  let C_piece : ℝ := two_pow * Mψ * C_u
  have hCpiece_nn : 0 ≤ C_piece := by positivity
  let C_tot : ℝ := Nι * C_piece
  refine ⟨ℓ₀, hℓ₀_pos, C_tot, ?_⟩
  intro ℓ hℓ_pos hℓ_le f g hf_ne hg_ne
  have hℓ_le1 : ℓ ≤ 1 := hℓ_le.trans hℓ₀_le_one
  set F_norm : ℝ := (holderNormM e ψ a f).toReal
  set G_norm : ℝ := (holderNormM e ψ a g).toReal
  have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
  have hG_nn : 0 ≤ G_norm := ENNReal.toReal_nonneg
  have hf_cont : Continuous f := continuous_of_holderNormM_ne_top e ψ hψ ha0 hf_ne
  have hg_cont : Continuous g := continuous_of_holderNormM_ne_top e ψ hψ ha0 hg_ne
  have hf_piece_ne : ∀ i, holderNorm a (localPiece e ψ i f) ≠ ⊤ := fun i htop =>
    hf_ne (ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, htop⟩)
  have hg_piece_ne : ∀ i, holderNorm a (localPiece e ψ i g) ≠ ⊤ := fun i htop =>
    hg_ne (ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, htop⟩)
  -- Step 4: Local Hölder increment bound on M in any chart i
  have h_inc : ∀ (u : M → ℝ) (hu_ne : holderNormM e ψ a u ≠ ⊤)
      (i : ι) (x₀ t : E n), x₀ ∈ cthickening ℓ₀ (eK i) → ‖x₀ - t‖ ≤ ℓ →
      ‖u ((e i).symm t) - u ((e i).symm x₀)‖ ≤
        C_lip ^ (a : ℝ) * (holderNormM e ψ a u).toReal * ℓ ^ (a : ℝ) := by
    intro u hu_ne i x₀ t hx₀ hxt
    have hu_piece_ne : ∀ j, holderNorm a (localPiece e ψ j u) ≠ ⊤ := fun j htop =>
      hu_ne (ENNReal.sum_eq_top.mpr ⟨j, Finset.mem_univ j, htop⟩)
    have hx₀_L : x₀ ∈ L i := cthickening_mono (by linarith) (eK i) hx₀
    have ht_L : t ∈ L i := by
      have h1 : t ∈ cthickening ℓ₀ (cthickening ℓ₀ (eK i)) :=
        closedBall_subset_cthickening hx₀ ℓ₀
          (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxt.trans hℓ_le)
      have h2 := cthickening_cthickening_subset hℓ₀_pos.le hℓ₀_pos.le (eK i) h1
      have h3 : ℓ₀ + ℓ₀ ≤ δ₁ := by linarith
      exact cthickening_mono h3 (eK i) h2
    set p₀ := (e i).symm x₀
    set q := (e i).symm t
    have hsum_diff : u q - u p₀ =
        ∑ j, (ofChart (e j) (localPiece e ψ j u) q - ofChart (e j) (localPiece e ψ j u) p₀) := by
      rw [Finset.sum_sub_distrib, sum_ofChart_localPiece e ψ hψ, sum_ofChart_localPiece e ψ hψ]
    rw [hsum_diff]
    calc ‖∑ j, (ofChart (e j) (localPiece e ψ j u) q - ofChart (e j) (localPiece e ψ j u) p₀)‖
        ≤ ∑ j, ‖ofChart (e j) (localPiece e ψ j u) q - ofChart (e j) (localPiece e ψ j u) p₀‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j, C_lip ^ (a : ℝ) * (holderNorm a (localPiece e ψ j u)).toReal * ℓ ^ (a : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hpK : p₀ ∈ K j ∨ q ∈ K j
          · -- Both x₀ and t lie in a ball of radius ℓ around a point of S i j, inside cthickening δ₂ (S i j)
            have hball_sub : ∃ c : E n, x₀ ∈ closedBall c ℓ ∧ t ∈ closedBall c ℓ ∧
                closedBall c ℓ ⊆ cthickening δ₂ (S i j) := by
              rcases hpK with hp0 | hq0
              · refine ⟨x₀, mem_closedBall_self hℓ_pos.le, ?_, ?_⟩
                · rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxt
                · exact (closedBall_subset_cthickening (show x₀ ∈ S i j from ⟨hx₀_L, hp0⟩) ℓ).trans
                    (cthickening_mono (hℓ_le.trans hℓ₀_le_δ₂) (S i j))
              · refine ⟨t, ?_, mem_closedBall_self hℓ_pos.le, ?_⟩
                · rw [mem_closedBall, dist_eq_norm]; exact hxt
                · exact (closedBall_subset_cthickening (show t ∈ S i j from ⟨ht_L, hq0⟩) ℓ).trans
                    (cthickening_mono (hℓ_le.trans hℓ₀_le_δ₂) (S i j))
            obtain ⟨c, hx₀c, htc, hcsub⟩ := hball_sub
            have hx₀O : x₀ ∈ O j i := hδ₂_sub_all i j (hcsub hx₀c)
            have htO : t ∈ O j i := hδ₂_sub_all i j (hcsub htc)
            have hp₀s : p₀ ∈ (e j).source := hx₀O.2
            have hqs : q ∈ (e j).source := htO.2
            simp only [ofChart, indicator_of_mem hqs, indicator_of_mem hp₀s, Function.comp_apply]
            have hτ_diff : ∀ z ∈ closedBall c ℓ,
                DifferentiableAt ℝ ((e j) ∘ (e i).symm) z := fun z hz =>
              ((contDiffOn_transition e he j i).differentiableOn (by simp)).differentiableAt
                ((hO_open j i).mem_nhds (hδ₂_sub_all i j (hcsub hz)))
            have hτ_mvt := Convex.norm_image_sub_le_of_norm_fderiv_le hτ_diff
              (fun z hz => hClip_bd i j z (hcsub hz)) (convex_closedBall c ℓ) hx₀c htc
            have hτ_dist : ‖(e j) q - (e j) p₀‖ ≤ C_lip * ℓ := by
              calc ‖(e j) q - (e j) p₀‖
                  ≤ C_lip * ‖t - x₀‖ := hτ_mvt
                _ = C_lip * ‖x₀ - t‖ := by rw [norm_sub_rev]
                _ ≤ C_lip * ℓ := mul_le_mul_of_nonneg_left hxt hClip_pos.le
            calc ‖localPiece e ψ j u (e j q) - localPiece e ψ j u (e j p₀)‖
                ≤ (holderNorm a (localPiece e ψ j u)).toReal *
                    ‖(e j) q - (e j) p₀‖ ^ (a : ℝ) :=
                  dist_le_holderNorm_toReal (hu_piece_ne j) _ _
              _ ≤ (holderNorm a (localPiece e ψ j u)).toReal * (C_lip * ℓ) ^ (a : ℝ) := by
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  exact Real.rpow_le_rpow (norm_nonneg _) hτ_dist a.coe_nonneg
              _ = C_lip ^ (a : ℝ) * (holderNorm a (localPiece e ψ j u)).toReal * ℓ ^ (a : ℝ) := by
                  rw [Real.mul_rpow hClip_pos.le hℓ_pos.le]; ring
          · push Not at hpK
            have hψp : ψ j p₀ = 0 := by
              by_contra hne; exact hpK.1 (subset_closure hne)
            have hψq : ψ j q = 0 := by
              by_contra hne; exact hpK.2 (subset_closure hne)
            rw [ofChart_localPiece_eq e ψ hψ j u q, ofChart_localPiece_eq e ψ hψ j u p₀,
              hψp, hψq]
            simp only [zero_mul, sub_self, norm_zero]
            positivity
      _ = C_lip ^ (a : ℝ) * (∑ j, (holderNorm a (localPiece e ψ j u)).toReal) * ℓ ^ (a : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = C_lip ^ (a : ℝ) * (holderNormM e ψ a u).toReal * ℓ ^ (a : ℝ) := by
          unfold holderNormM
          rw [ENNReal.toReal_sum (fun j _ => hu_piece_ne j)]
  -- Step 5: Generic chart-pullback derivative bound for a smooth function supported in cthickening ℓ₀ (eK i)
  have h_pullback_smooth : ∀ (i j : ι) (v : E n → ℝ),
      ContDiff ℝ ∞ v → tsupport v ⊆ cthickening ℓ₀ (eK i) →
      ContDiffOn ℝ ∞ (inChart (e j) (ofChart (e i) v)) (e j).target := by
    intro i j v hv_cd hv_supp
    have hv_zero_outside : ∀ p : M, p ∉ P_set i → ofChart (e i) v p = 0 := by
      intro p hp
      by_cases hps : p ∈ (e i).source
      · simp only [ofChart, indicator_of_mem hps, Function.comp_apply]
        by_contra hne
        exact hp ⟨e i p, hv_supp (subset_closure hne), (e i).left_inv hps⟩
      · simp [ofChart, indicator_of_notMem hps]
    intro x hx
    by_cases hxO : x ∈ O i j
    · have hmem : O i j ∈ 𝓝 x := (hO_open i j).mem_nhds hxO
      have hcomp : ContDiffAt ℝ ∞ (v ∘ (e i) ∘ (e j).symm) x :=
        hv_cd.contDiffAt.comp x ((contDiffOn_transition e he i j).contDiffAt hmem)
      refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hmem] with y hy
      simp [inChart, ofChart, indicator_of_mem hy.1,
        indicator_of_mem (show (e j).symm y ∈ (e i).source from hy.2)]
    · have hpP : (e j).symm x ∉ P_set i := by
        intro hmemP
        apply hxO
        refine ⟨hx, ?_⟩
        rcases hmemP with ⟨z, hz, hzx⟩
        rw [mem_preimage, ← hzx]
        exact (e i).map_target (hL_sub i (cthickening_mono (by linarith) (eK i) hz))
      have hopen : (e j).target ∩ (e j).symm ⁻¹' (P_set i)ᶜ ∈ 𝓝 x := by
        refine IsOpen.mem_nhds ?_ ⟨hx, hpP⟩
        exact (e j).symm.continuousOn.isOpen_inter_preimage (e j).open_target
          (hP_compact i).isClosed.isOpen_compl
      refine ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen] with y hy
      simp [inChart, indicator_of_mem hy.1, hv_zero_outside ((e j).symm y) hy.2]
  have h_pullback_bound : ∀ (i j : ι) (v : E n → ℝ),
      ContDiff ℝ ∞ v → tsupport v ⊆ cthickening ℓ₀ (eK i) →
      ∀ (x₀ : E n), x₀ ∈ eK j → ∀ (k : ℕ), k ≤ r → ∀ (B : ℝ), 0 ≤ B →
      (x₀ ∈ W i j → ∀ m ≤ k, ‖iteratedFDeriv ℝ m v ((e i) ((e j).symm x₀))‖ ≤ B) →
      ‖iteratedFDerivWithin ℝ k (inChart (e j) (ofChart (e i) v)) (e j).target x₀‖ ≤
        K_comp * B := by
    intro i j v hv_cd hv_supp x₀ hx₀ k hkr B hB hv_bd
    have hx₀_t : x₀ ∈ (e j).target := heK_sub j hx₀
    by_cases hxW : x₀ ∈ W i j
    · have hxO : x₀ ∈ O i j := hW_sub i j hxW
      have hmem : O i j ∈ 𝓝 x₀ := (hO_open i j).mem_nhds hxO
      have heq : inChart (e j) (ofChart (e i) v) =ᶠ[𝓝 x₀] (v ∘ ((e i) ∘ (e j).symm)) := by
        filter_upwards [hmem] with y hy
        simp [inChart, ofChart, indicator_of_mem hy.1,
          indicator_of_mem (show (e j).symm y ∈ (e i).source from hy.2)]
      rw [iteratedFDerivWithin_of_isOpen k (e j).open_target hx₀_t,
          (Filter.EventuallyEq.iteratedFDeriv ℝ heq k).eq_of_nhds,
          ← iteratedFDerivWithin_of_isOpen k (hO_open i j) hxO]
      have hcomp := norm_iteratedFDerivWithin_comp_le
        (hv_cd.contDiffOn (s := univ)) (contDiffOn_transition e he i j)
        (n := k) (N := ∞) (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ (hO_open i j).uniqueDiffOn
        (mapsTo_univ _ _) hxO
        (fun m hm => by
          rw [iteratedFDerivWithin_univ]
          exact hv_bd hxW m hm)
        (fun m hm1 hmk => hD_pow i j m hm1 (hmk.trans hkr) x₀ hxW)
      have hfac : (k.factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hkr
      have hDk : D ^ k ≤ D ^ r := pow_le_pow_right₀ hD_ge1 hkr
      calc ‖iteratedFDerivWithin ℝ k (v ∘ ((e i) ∘ (e j).symm)) (O i j) x₀‖
          ≤ (k.factorial : ℝ) * B * D ^ k := hcomp
        _ = ((k.factorial : ℝ) * D ^ k) * B := by ring
        _ ≤ K_comp * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB
            exact mul_le_mul hfac hDk (by positivity) (by positivity)
    · -- x₀ ∉ W i j, so (e j).symm x₀ ∉ P_set i, so function vanishes on a neighborhood of x₀
      have hpK : (e j).symm x₀ ∈ K j := by
        rcases hx₀ with ⟨p, hp, rfl⟩
        rwa [(e j).left_inv (hψ j hp)]
      have hpP : (e j).symm x₀ ∉ P_set i := fun hP =>
        hxW ⟨(e j).symm x₀, ⟨hpK, hP⟩, (e j).right_inv hx₀_t⟩
      have hopen : (e j).target ∩ (e j).symm ⁻¹' (P_set i)ᶜ ∈ 𝓝 x₀ :=
        IsOpen.mem_nhds
          ((e j).symm.continuousOn.isOpen_inter_preimage (e j).open_target
            (hP_compact i).isClosed.isOpen_compl)
          ⟨hx₀_t, hpP⟩
      have heq0 : inChart (e j) (ofChart (e i) v) =ᶠ[𝓝 x₀] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen] with y hy
        simp only [inChart, indicator_of_mem hy.1, Function.comp_apply]
        by_cases hys : (e j).symm y ∈ (e i).source
        · simp only [ofChart, indicator_of_mem hys, Function.comp_apply]
          by_contra hne
          exact hy.2 ⟨e i ((e j).symm y), hv_supp (subset_closure hne), (e i).left_inv hys⟩
        · simp [ofChart, indicator_of_notMem hys]
      rw [iteratedFDerivWithin_of_isOpen k (e j).open_target hx₀_t,
          (Filter.EventuallyEq.iteratedFDeriv ℝ heq0 k).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ k (fun _ : E n => (0 : ℝ)) x₀ = 0 := by
        cases k with
        | zero => ext; simp
        | succ k => simp
      rw [h0, norm_zero]
      exact mul_nonneg (by linarith) hB
  -- Step 6: Main pointwise bound in chart j at x₀ ∈ eK j
  have h_chart_bound : ∀ j : ι, ∀ k ≤ r, ∀ x₀ : E n,
      ‖iteratedFDeriv ℝ k (localPiece e ψ j (fun p =>
          mollify e ψ φ ℓ (fun q => f q * g q) p -
            mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p)) x₀‖ ≤
        C_piece * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
    intro j k hkr x₀
    set u : M → ℝ := fun p =>
      mollify e ψ φ ℓ (fun q => f q * g q) p - mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p
    by_cases hx₀ : x₀ ∈ eK j
    · have hx₀_t : x₀ ∈ (e j).target := heK_sub j hx₀
      set p₀ : M := (e j).symm x₀
      set δf : M → ℝ := fun q => f q - f p₀
      set δg : M → ℝ := fun q => g q - g p₀
      set oneM : M → ℝ := fun _ => (1 : ℝ)
      set h_ℓ : M → ℝ := mollify e ψ φ ℓ oneM
      set d_ℓ : M → ℝ := fun q => 1 - h_ℓ q
      -- Continuous helper functions
      have hδf_cont : Continuous δf := hf_cont.sub continuous_const
      have hδg_cont : Continuous δg := hg_cont.sub continuous_const
      have hδfg_cont : Continuous (fun q => δf q * δg q) := hδf_cont.mul hδg_cont
      -- Algebraic decomposition of u on M
      have hu_decomp : ∀ q : M, u q =
          f p₀ * g p₀ * (h_ℓ q * d_ℓ q) +
          f p₀ * (d_ℓ q * mollify e ψ φ ℓ δg q) +
          g p₀ * (d_ℓ q * mollify e ψ φ ℓ δf q) +
          mollify e ψ φ ℓ (fun z => δf z * δg z) q -
          mollify e ψ φ ℓ δf q * mollify e ψ φ ℓ δg q := by
        intro q
        have hf_eq : f = fun z => f p₀ * oneM z + δf z := by ext z; simp [oneM, δf]
        have hg_eq : g = fun z => g p₀ * oneM z + δg z := by ext z; simp [oneM, δg]
        have hfg_eq : (fun z => f z * g z) = fun z =>
            ((f p₀ * g p₀) * oneM z + f p₀ * δg z) + (g p₀ * δf z + δf z * δg z) := by
          ext z; simp [oneM, δf, δg]; ring
        have hm_f : mollify e ψ φ ℓ f q = f p₀ * h_ℓ q + mollify e ψ φ ℓ δf q := by
          conv_lhs => rw [hf_eq]
          have h1 := mollify_add e ψ hφ hℓ_pos
            (u := fun z => f p₀ * oneM z) (v := δf)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ (continuous_const.mul continuous_const) i)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ hδf_cont i) q
          rw [h1, mollify_const_mul]
        have hm_g : mollify e ψ φ ℓ g q = g p₀ * h_ℓ q + mollify e ψ φ ℓ δg q := by
          conv_lhs => rw [hg_eq]
          have h1 := mollify_add e ψ hφ hℓ_pos
            (u := fun z => g p₀ * oneM z) (v := δg)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ (continuous_const.mul continuous_const) i)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ hδg_cont i) q
          rw [h1, mollify_const_mul]
        have hm_fg : mollify e ψ φ ℓ (fun z => f z * g z) q =
            (f p₀ * g p₀) * h_ℓ q + f p₀ * mollify e ψ φ ℓ δg q +
            g p₀ * mollify e ψ φ ℓ δf q + mollify e ψ φ ℓ (fun z => δf z * δg z) q := by
          conv_lhs => rw [hfg_eq]
          have h1 := mollify_add e ψ hφ hℓ_pos
            (u := fun z => (f p₀ * g p₀) * oneM z + f p₀ * δg z)
            (v := fun z => g p₀ * δf z + δf z * δg z)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ
              ((continuous_const.mul continuous_const).add (continuous_const.mul hδg_cont)) i)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ
              ((continuous_const.mul hδf_cont).add hδfg_cont) i) q
          have h2 := mollify_add e ψ hφ hℓ_pos
            (u := fun z => (f p₀ * g p₀) * oneM z)
            (v := fun z => f p₀ * δg z)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ (continuous_const.mul continuous_const) i)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ (continuous_const.mul hδg_cont) i) q
          have h3 := mollify_add e ψ hφ hℓ_pos
            (u := fun z => g p₀ * δf z)
            (v := fun z => δf z * δg z)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ (continuous_const.mul hδf_cont) i)
            (fun i => localPiece_locallyIntegrable_of_continuous e ψ hψ hδfg_cont i) q
          rw [h1, h2, h3, mollify_const_mul, mollify_const_mul, mollify_const_mul]
          ring
        simp only [u, d_ℓ, hm_fg, hm_f, hm_g]
        ring
      -- Smoothness on (e j).target of inChart (e j) (mollify w) for any continuous w
      have h_moll_cd : ∀ w : M → ℝ, Continuous w →
          ContDiffOn ℝ ∞ (inChart (e j) (mollify e ψ φ ℓ w)) (e j).target := by
        intro w hw
        have heq : EqOn (inChart (e j) (mollify e ψ φ ℓ w))
            (fun x => ∑ i, inChart (e j) (ofChart (e i)
              (convolution (localPiece e ψ i w) (rescale φ ℓ)
                (ContinuousLinearMap.lsmul ℝ ℝ) volume)) x) (e j).target := by
          intro x hx
          simp [inChart, mollify, indicator_of_mem hx]
        refine ContDiffOn.congr ?_ heq
        refine ContDiffOn.sum fun i _ => h_pullback_smooth i j _ ?_ ?_
        · exact (hasCompactSupport_rescale hφ hℓ_pos).contDiff_convolution_right
            (ContinuousLinearMap.lsmul ℝ ℝ)
            (localPiece_locallyIntegrable_of_continuous e ψ hψ hw i)
            (rescale_contDiff hφ ℓ)
        · exact (tsupport_conv_rescale_subset e ψ hψ hφ hℓ_pos i w).trans
            (cthickening_mono hℓ_le (eK i))
      -- Bound 1: inChart (e j) d_ℓ
      have hd_cd : ContDiffOn ℝ ∞ (inChart (e j) d_ℓ) (e j).target := by
        have heq : EqOn (inChart (e j) d_ℓ)
            (fun x => (1 : ℝ) - inChart (e j) h_ℓ x) (e j).target := by
          intro x hx; simp [inChart, d_ℓ, indicator_of_mem hx]
        exact (contDiffOn_const.sub (h_moll_cd oneM continuous_const)).congr heq
      have hd_bd : ∀ m ≤ r,
          ‖iteratedFDerivWithin ℝ m (inChart (e j) d_ℓ) (e j).target x₀‖ ≤ C_d * ℓ ^ 2 := by
        intro m hm
        have heq : EqOn (inChart (e j) d_ℓ)
            (fun x => ∑ i, inChart (e j) (ofChart (e i)
              (fun y => inChart (e i) (ψ i) y -
                convolution (inChart (e i) (ψ i)) (rescale φ ℓ)
                  (ContinuousLinearMap.lsmul ℝ ℝ) volume y)) x) (e j).target := by
          intro x hx
          simp only [inChart, d_ℓ, h_ℓ, mollify, indicator_of_mem hx, Function.comp_apply]
          have h1 : (1 : ℝ) = ∑ i, ofChart (e i) (inChart (e i) (ψ i)) ((e j).symm x) := by
            have := sum_ofChart_localPiece e ψ hψ oneM ((e j).symm x)
            simpa [localPiece, oneM] using this.symm
          rw [h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hps : (e j).symm x ∈ (e i).source
          · simp only [ofChart, localPiece, oneM, indicator_of_mem hps, mul_one, Function.comp_apply]
            rfl
          · simp [ofChart, indicator_of_notMem hps]
        rw [iteratedFDerivWithin_congr heq hx₀_t]
        have hterm_cd : ∀ i, ContDiffOn ℝ ∞
            (inChart (e j) (ofChart (e i)
              (fun y => inChart (e i) (ψ i) y -
                convolution (inChart (e i) (ψ i)) (rescale φ ℓ)
                  (ContinuousLinearMap.lsmul ℝ ℝ) volume y))) (e j).target := by
          intro i
          refine h_pullback_smooth i j _ ?_ ?_
          · exact (contDiff_inChart_psi e ψ he hψ i).sub
              ((hasCompactSupport_rescale hφ hℓ_pos).contDiff_convolution_right
                (ContinuousLinearMap.lsmul ℝ ℝ)
                (contDiff_inChart_psi e ψ he hψ i).continuous.locallyIntegrable
                (rescale_contDiff hφ ℓ))
          · refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
            · have hsub1 : tsupport (inChart (e i) (ψ i)) ⊆ eK i := by
                simpa [localPiece, oneM] using tsupport_localPiece_subset e ψ hψ i oneM
              exact hsub1.trans (self_subset_cthickening (E := eK i) (δ := ℓ₀))
            · have hsub2 := tsupport_conv_rescale_subset e ψ hψ hφ hℓ_pos i oneM
              have hsub2' : tsupport (convolution (inChart (e i) (ψ i)) (rescale φ ℓ)
                  (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆ cthickening ℓ (eK i) := by
                simpa [localPiece, oneM] using hsub2
              exact hsub2'.trans (cthickening_mono hℓ_le (eK i))
        rw [iteratedFDerivWithin_fun_sum_apply (e j).open_target.uniqueDiffOn hx₀_t
          (fun i _ => ((hterm_cd i).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)]
        calc ‖∑ i, iteratedFDerivWithin ℝ m _ (e j).target x₀‖
            ≤ ∑ i, ‖iteratedFDerivWithin ℝ m _ (e j).target x₀‖ := norm_sum_le _ _
          _ ≤ ∑ _i : ι, K_comp * (Mψ * ℓ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine h_pullback_bound i j _ ?_ ?_ x₀ hx₀ m hm (Mψ * ℓ ^ 2) (by positivity) ?_
              · exact (contDiff_inChart_psi e ψ he hψ i).sub
                  ((hasCompactSupport_rescale hφ hℓ_pos).contDiff_convolution_right
                    (ContinuousLinearMap.lsmul ℝ ℝ)
                    (contDiff_inChart_psi e ψ he hψ i).continuous.locallyIntegrable
                    (rescale_contDiff hφ ℓ))
              · refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
                · have hsub1 : tsupport (inChart (e i) (ψ i)) ⊆ eK i := by
                    simpa [localPiece, oneM] using tsupport_localPiece_subset e ψ hψ i oneM
                  exact hsub1.trans (self_subset_cthickening (E := eK i) (δ := ℓ₀))
                · have hsub2 := tsupport_conv_rescale_subset e ψ hψ hφ hℓ_pos i oneM
                  have hsub2' : tsupport (convolution (inChart (e i) (ψ i)) (rescale φ ℓ)
                      (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆ cthickening ℓ (eK i) := by
                    simpa [localPiece, oneM] using hsub2
                  exact hsub2'.trans (cthickening_mono hℓ_le (eK i))
              · intro _ s hsm
                exact norm_iteratedFDeriv_inChart_psi_sub_conv_le e ψ he hψ hφ hℓ_pos i s
                  ((e i) ((e j).symm x₀)) (fun z => hMψ_bd i (s + 2) (by omega) z)
          _ = C_d * ℓ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp only [C_d, Nι]; ring
      -- Bound 2: inChart (e j) h_ℓ
      have hh_cd : ContDiffOn ℝ ∞ (inChart (e j) h_ℓ) (e j).target :=
        h_moll_cd oneM continuous_const
      have hh_bd : ∀ m ≤ r,
          ‖iteratedFDerivWithin ℝ m (inChart (e j) h_ℓ) (e j).target x₀‖ ≤ C_h := by
        intro m hm
        have heq : EqOn (inChart (e j) h_ℓ)
            (fun x => (1 : ℝ) - inChart (e j) d_ℓ x) (e j).target := by
          intro x hx; simp [inChart, d_ℓ, indicator_of_mem hx]
        rw [iteratedFDerivWithin_congr heq hx₀_t]
        rw [fun_iteratedFDerivWithin_sub_apply (contDiffWithinAt_const)
          ((hd_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t) (e j).open_target.uniqueDiffOn hx₀_t]
        have h1 : ‖iteratedFDerivWithin ℝ m (fun _ : E n => (1 : ℝ)) (e j).target x₀‖ ≤ 1 := by
          cases m with
          | zero => simp
          | succ m =>
            rw [iteratedFDerivWithin_of_isOpen (m + 1) (e j).open_target hx₀_t]
            simp [iteratedFDeriv_succ_const]
        have hℓ2 : ℓ ^ 2 ≤ 1 := by nlinarith
        calc ‖iteratedFDerivWithin ℝ m (fun _ => (1 : ℝ)) (e j).target x₀ -
              iteratedFDerivWithin ℝ m (inChart (e j) d_ℓ) (e j).target x₀‖
            ≤ ‖iteratedFDerivWithin ℝ m (fun _ => (1 : ℝ)) (e j).target x₀‖ +
              ‖iteratedFDerivWithin ℝ m (inChart (e j) d_ℓ) (e j).target x₀‖ :=
              norm_sub_le _ _
          _ ≤ 1 + C_d * ℓ ^ 2 := add_le_add h1 (hd_bd m hm)
          _ ≤ 1 + C_d * 1 := by gcongr
          _ = C_h := by simp [C_h]
      -- Helper for mollify of δf, δg, δf*δg
      have h_moll_bound : ∀ (w : M → ℝ) (hw_cont : Continuous w) (B_w : ℝ) (hBw : 0 ≤ B_w)
          (exp_w : ℝ),
          (∀ (i : ι), x₀ ∈ W i j → ∀ (t : E n), ‖(e i) p₀ - t‖ ≤ ℓ →
            ‖localPiece e ψ i w t‖ ≤ B_w * ℓ ^ exp_w) →
          ∀ m ≤ r,
            ‖iteratedFDerivWithin ℝ m (inChart (e j) (mollify e ψ φ ℓ w)) (e j).target x₀‖ ≤
              Nι * K_comp * (B_w * Mφ) * ℓ ^ (exp_w - (m : ℝ)) := by
        intro w hw_cont B_w hBw exp_w hw_bd m hm
        have heq : EqOn (inChart (e j) (mollify e ψ φ ℓ w))
            (fun x => ∑ i, inChart (e j) (ofChart (e i)
              (convolution (localPiece e ψ i w) (rescale φ ℓ)
                (ContinuousLinearMap.lsmul ℝ ℝ) volume)) x) (e j).target := by
          intro x hx; simp [inChart, mollify, indicator_of_mem hx]
        rw [iteratedFDerivWithin_congr heq hx₀_t]
        have hterm_cd : ∀ i, ContDiffOn ℝ ∞
            (inChart (e j) (ofChart (e i)
              (convolution (localPiece e ψ i w) (rescale φ ℓ)
                (ContinuousLinearMap.lsmul ℝ ℝ) volume))) (e j).target := by
          intro i
          refine h_pullback_smooth i j _ ?_ ?_
          · exact (hasCompactSupport_rescale hφ hℓ_pos).contDiff_convolution_right
              (ContinuousLinearMap.lsmul ℝ ℝ)
              (localPiece_locallyIntegrable_of_continuous e ψ hψ hw_cont i)
              (rescale_contDiff hφ ℓ)
          · exact (tsupport_conv_rescale_subset e ψ hψ hφ hℓ_pos i w).trans
              (cthickening_mono hℓ_le (eK i))
        rw [iteratedFDerivWithin_fun_sum_apply (e j).open_target.uniqueDiffOn hx₀_t
          (fun i _ => ((hterm_cd i).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)]
        calc ‖∑ i, iteratedFDerivWithin ℝ m _ (e j).target x₀‖
            ≤ ∑ i, ‖iteratedFDerivWithin ℝ m _ (e j).target x₀‖ := norm_sum_le _ _
          _ ≤ ∑ _i : ι, K_comp * (B_w * Mφ * ℓ ^ (exp_w - (m : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine h_pullback_bound i j _ ?_ ?_ x₀ hx₀ m hm
                (B_w * Mφ * ℓ ^ (exp_w - (m : ℝ))) (by positivity) ?_
              · exact (hasCompactSupport_rescale hφ hℓ_pos).contDiff_convolution_right
                  (ContinuousLinearMap.lsmul ℝ ℝ)
                  (localPiece_locallyIntegrable_of_continuous e ψ hψ hw_cont i)
                  (rescale_contDiff hφ ℓ)
              · exact (tsupport_conv_rescale_subset e ψ hψ hφ hℓ_pos i w).trans
                  (cthickening_mono hℓ_le (eK i))
              · intro hxW s hsm
                set y₀ := (e i) p₀
                have hconv := norm_iteratedFDeriv_conv_rescale_le hφ hℓ_pos
                  (localPiece_locallyIntegrable_of_continuous e ψ hψ hw_cont i) s y₀
                  (by positivity) (fun t ht => hw_bd i hxW t ht)
                have hpow_le : ℓ ^ exp_w * (ℓ ^ s)⁻¹ ≤ ℓ ^ (exp_w - (m : ℝ)) := by
                  rw [← Real.rpow_natCast ℓ s, ← Real.rpow_neg hℓ_pos.le,
                    ← Real.rpow_add hℓ_pos, ← sub_eq_add_neg]
                  exact rpow_le_rpow_of_le_one hℓ_pos hℓ_le1 (by
                    have : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
                    linarith)
                calc ‖iteratedFDeriv ℝ s _ y₀‖
                    ≤ (B_w * ℓ ^ exp_w) * (ℓ ^ s)⁻¹ * ∫ z : E n, ‖iteratedFDeriv ℝ s φ z‖ := hconv
                  _ = B_w * (∫ z : E n, ‖iteratedFDeriv ℝ s φ z‖) * (ℓ ^ exp_w * (ℓ ^ s)⁻¹) := by
                      ring
                  _ ≤ B_w * Mφ * ℓ ^ (exp_w - (m : ℝ)) := by
                      have hint_nn : 0 ≤ ∫ z : E n, ‖iteratedFDeriv ℝ s φ z‖ :=
                        integral_nonneg fun z => norm_nonneg _
                      exact mul_le_mul
                        (mul_le_mul_of_nonneg_left (hMφ_bd s (hsm.trans hm)) hBw)
                        hpow_le (by positivity) (by positivity)
          _ = Nι * K_comp * (B_w * Mφ) * ℓ ^ (exp_w - (m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp only [Nι]; ring
      -- Helper: if x₀ ∈ W i j then (e i) p₀ ∈ cthickening ℓ₀ (eK i) and (e i).symm ((e i) p₀) = p₀
      have hW_mem : ∀ i, x₀ ∈ W i j →
          (e i) p₀ ∈ cthickening ℓ₀ (eK i) ∧ (e i).symm ((e i) p₀) = p₀ := by
        intro i hxW
        rcases hxW with ⟨p, ⟨hpK, ⟨z, hz, rfl⟩⟩, hpx⟩
        have hp_eq : p₀ = (e i).symm z := by
          rw [show p₀ = (e j).symm x₀ from rfl, ← hpx, (e j).left_inv (hψ j hpK)]
        have hz_t : z ∈ (e i).target := hL_sub i (cthickening_mono (by linarith) (eK i) hz)
        have h1 : (e i) p₀ = z := by rw [hp_eq, (e i).right_inv hz_t]
        exact ⟨h1 ▸ hz, by rw [h1, hp_eq]⟩
      have hψ_le_one : ∀ i p, ‖ψ i p‖ ≤ 1 := fun i p => by
        rw [Real.norm_of_nonneg (ψ.nonneg i p)]
        exact ψ.le_one i p
      -- Bound 3: inChart (e j) (mollify δf)
      have hδf_bd : ∀ m ≤ r,
          ‖iteratedFDerivWithin ℝ m (inChart (e j) (mollify e ψ φ ℓ δf)) (e j).target x₀‖ ≤
            C_f * F_norm * ℓ ^ ((a : ℝ) - (m : ℝ)) := by
        intro m hm
        have hstep := h_moll_bound δf hδf_cont (C_lip ^ (a : ℝ) * F_norm) (by positivity) (a : ℝ)
          (fun i hxW t ht => by
            obtain ⟨hy_mem, hy_inv⟩ := hW_mem i hxW
            by_cases htt : t ∈ (e i).target
            · simp only [localPiece, inChart, indicator_of_mem htt, Function.comp_apply, norm_mul]
              have hinc := h_inc f hf_ne i ((e i) p₀) t hy_mem ht
              rw [hy_inv] at hinc
              calc ‖ψ i ((e i).symm t)‖ * ‖δf ((e i).symm t)‖
                  ≤ 1 * (C_lip ^ (a : ℝ) * F_norm * ℓ ^ (a : ℝ)) :=
                    mul_le_mul (hψ_le_one i _) hinc (norm_nonneg _) zero_le_one
                _ = C_lip ^ (a : ℝ) * F_norm * ℓ ^ (a : ℝ) := one_mul _
            · simp only [localPiece, inChart, indicator_of_notMem htt, norm_zero]
              positivity)
          m hm
        convert hstep using 1
        simp only [C_f]; ring
      -- Bound 4: inChart (e j) (mollify δg)
      have hδg_bd : ∀ m ≤ r,
          ‖iteratedFDerivWithin ℝ m (inChart (e j) (mollify e ψ φ ℓ δg)) (e j).target x₀‖ ≤
            C_f * G_norm * ℓ ^ ((a : ℝ) - (m : ℝ)) := by
        intro m hm
        have hstep := h_moll_bound δg hδg_cont (C_lip ^ (a : ℝ) * G_norm) (by positivity) (a : ℝ)
          (fun i hxW t ht => by
            obtain ⟨hy_mem, hy_inv⟩ := hW_mem i hxW
            by_cases htt : t ∈ (e i).target
            · simp only [localPiece, inChart, indicator_of_mem htt, Function.comp_apply, norm_mul]
              have hinc := h_inc g hg_ne i ((e i) p₀) t hy_mem ht
              rw [hy_inv] at hinc
              calc ‖ψ i ((e i).symm t)‖ * ‖δg ((e i).symm t)‖
                  ≤ 1 * (C_lip ^ (a : ℝ) * G_norm * ℓ ^ (a : ℝ)) :=
                    mul_le_mul (hψ_le_one i _) hinc (norm_nonneg _) zero_le_one
                _ = C_lip ^ (a : ℝ) * G_norm * ℓ ^ (a : ℝ) := one_mul _
            · simp only [localPiece, inChart, indicator_of_notMem htt, norm_zero]
              positivity)
          m hm
        convert hstep using 1
        simp only [C_f]; ring
      -- Bound 5: inChart (e j) (mollify (δf * δg))
      have hδfg_bd : ∀ m ≤ r,
          ‖iteratedFDerivWithin ℝ m (inChart (e j) (mollify e ψ φ ℓ (fun z => δf z * δg z)))
            (e j).target x₀‖ ≤ C_fg * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (m : ℝ)) := by
        intro m hm
        have hstep := h_moll_bound (fun z => δf z * δg z) hδfg_cont
          (C_lip ^ (2 * (a : ℝ)) * F_norm * G_norm) (by positivity) (2 * (a : ℝ))
          (fun i hxW t ht => by
            obtain ⟨hy_mem, hy_inv⟩ := hW_mem i hxW
            by_cases htt : t ∈ (e i).target
            · simp only [localPiece, inChart, indicator_of_mem htt, Function.comp_apply, norm_mul]
              have hincf := h_inc f hf_ne i ((e i) p₀) t hy_mem ht
              have hincg := h_inc g hg_ne i ((e i) p₀) t hy_mem ht
              rw [hy_inv] at hincf hincg
              have h2a_clip : C_lip ^ (a : ℝ) * C_lip ^ (a : ℝ) = C_lip ^ (2 * (a : ℝ)) := by
                rw [← Real.rpow_add hClip_pos, two_mul]
              have h2a_ell : ℓ ^ (a : ℝ) * ℓ ^ (a : ℝ) = ℓ ^ (2 * (a : ℝ)) := by
                rw [← Real.rpow_add hℓ_pos, two_mul]
              calc ‖ψ i ((e i).symm t)‖ * (‖δf ((e i).symm t)‖ * ‖δg ((e i).symm t)‖)
                  ≤ 1 * ((C_lip ^ (a : ℝ) * F_norm * ℓ ^ (a : ℝ)) *
                      (C_lip ^ (a : ℝ) * G_norm * ℓ ^ (a : ℝ))) :=
                    mul_le_mul (hψ_le_one i _)
                      (mul_le_mul hincf hincg (norm_nonneg _) (by positivity))
                      (by positivity) zero_le_one
                _ = (C_lip ^ (a : ℝ) * C_lip ^ (a : ℝ)) * F_norm * G_norm *
                      (ℓ ^ (a : ℝ) * ℓ ^ (a : ℝ)) := by ring
                _ = C_lip ^ (2 * (a : ℝ)) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ)) := by
                    rw [h2a_clip, h2a_ell]
            · simp only [localPiece, inChart, indicator_of_notMem htt, norm_zero]
              positivity)
          m hm
        convert hstep using 1
        simp only [C_fg]; ring
      -- Helper: sum of binomial coefficients ≤ 2 ^ r
      have hchoose_sum : ∀ m ≤ r, (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) ≤ two_pow := by
        intro m hm
        have h1 : (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [h1]
        exact pow_le_pow_right₀ (by norm_num) hm
      -- Bound on inChart (e j) u for every m ≤ r
      have hfp0 : ‖f p₀‖ ≤ F_norm := norm_le_holderNormM_toReal e ψ hψ hf_ne p₀
      have hgp0 : ‖g p₀‖ ≤ G_norm := norm_le_holderNormM_toReal e ψ hψ hg_ne p₀
      set T1 : E n → ℝ := fun x => f p₀ * g p₀ * (inChart (e j) h_ℓ x * inChart (e j) d_ℓ x)
      set T2 : E n → ℝ := fun x => f p₀ * (inChart (e j) d_ℓ x * inChart (e j) (mollify e ψ φ ℓ δg) x)
      set T3 : E n → ℝ := fun x => g p₀ * (inChart (e j) d_ℓ x * inChart (e j) (mollify e ψ φ ℓ δf) x)
      set T4 : E n → ℝ := inChart (e j) (mollify e ψ φ ℓ (fun z => δf z * δg z))
      set T5 : E n → ℝ := fun x => inChart (e j) (mollify e ψ φ ℓ δf) x * inChart (e j) (mollify e ψ φ ℓ δg) x
      have hT1_cd : ContDiffOn ℝ ∞ T1 (e j).target := contDiffOn_const.mul (hh_cd.mul hd_cd)
      have hT2_cd : ContDiffOn ℝ ∞ T2 (e j).target :=
        contDiffOn_const.mul (hd_cd.mul (h_moll_cd δg hδg_cont))
      have hT3_cd : ContDiffOn ℝ ∞ T3 (e j).target :=
        contDiffOn_const.mul (hd_cd.mul (h_moll_cd δf hδf_cont))
      have hT4_cd : ContDiffOn ℝ ∞ T4 (e j).target := h_moll_cd (fun z => δf z * δg z) hδfg_cont
      have hT5_cd : ContDiffOn ℝ ∞ T5 (e j).target :=
        (h_moll_cd δf hδf_cont).mul (h_moll_cd δg hδg_cont)
      have hu_eq : EqOn (inChart (e j) u) (fun x => T1 x + T2 x + T3 x + T4 x - T5 x) (e j).target := by
        intro x hx
        simp only [inChart, indicator_of_mem hx, Function.comp_apply, T1, T2, T3, T4, T5]
        exact hu_decomp ((e j).symm x)
      have hu_cd : ContDiffOn ℝ ∞ (inChart (e j) u) (e j).target :=
        ((((hT1_cd.add hT2_cd).add hT3_cd).add hT4_cd).sub hT5_cd).congr hu_eq
      have ha_le1 : (a : ℝ) ≤ 1 := ha1
      have hu_bd : ∀ m ≤ r,
          ‖iteratedFDerivWithin ℝ m (inChart (e j) u) (e j).target x₀‖ ≤
            C_u * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
        intro m hm
        have hm_le_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hm
        rw [iteratedFDerivWithin_congr hu_eq hx₀_t]
        have hsub_t := fun_iteratedFDerivWithin_sub_apply
          (((((hT1_cd.add hT2_cd).add hT3_cd).add hT4_cd).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
          ((hT5_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t) (e j).open_target.uniqueDiffOn hx₀_t (i := m)
        have hadd4 := fun_iteratedFDerivWithin_add_apply
          ((((hT1_cd.add hT2_cd).add hT3_cd).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
          ((hT4_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t) (e j).open_target.uniqueDiffOn hx₀_t (i := m)
        have hadd3 := fun_iteratedFDerivWithin_add_apply
          (((hT1_cd.add hT2_cd).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
          ((hT3_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t) (e j).open_target.uniqueDiffOn hx₀_t (i := m)
        have hadd2 := fun_iteratedFDerivWithin_add_apply
          ((hT1_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
          ((hT2_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t) (e j).open_target.uniqueDiffOn hx₀_t (i := m)
        -- Bound each T1..T5
        have hT1_bd : ‖iteratedFDerivWithin ℝ m T1 (e j).target x₀‖ ≤
            (two_pow * C_h * C_d) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
          have hsmul : iteratedFDerivWithin ℝ m T1 (e j).target x₀ =
              (f p₀ * g p₀) • iteratedFDerivWithin ℝ m
                (fun x => inChart (e j) h_ℓ x * inChart (e j) d_ℓ x) (e j).target x₀ := by
            have hT1_eq : T1 = (f p₀ * g p₀) • fun x => inChart (e j) h_ℓ x * inChart (e j) d_ℓ x := by
              ext x; simp [T1, smul_eq_mul]
            rw [hT1_eq]
            exact iteratedFDerivWithin_const_smul_apply
              (((hh_cd.mul hd_cd).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
              (e j).open_target.uniqueDiffOn hx₀_t
          rw [hsmul, norm_smul, norm_mul]
          have hmul := norm_iteratedFDerivWithin_mul_le hh_cd hd_cd
            (e j).open_target.uniqueDiffOn hx₀_t (n := m) (WithTop.coe_le_coe.mpr le_top)
          have hsum_le : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                ‖iteratedFDerivWithin ℝ s (inChart (e j) h_ℓ) (e j).target x₀‖ *
                ‖iteratedFDerivWithin ℝ (m - s) (inChart (e j) d_ℓ) (e j).target x₀‖ ≤
              two_pow * C_h * C_d * ℓ ^ 2 := by
            calc ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                    ‖iteratedFDerivWithin ℝ s (inChart (e j) h_ℓ) (e j).target x₀‖ *
                    ‖iteratedFDerivWithin ℝ (m - s) (inChart (e j) d_ℓ) (e j).target x₀‖
                ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * C_h * (C_d * ℓ ^ 2) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                  exact mul_le_mul
                    (mul_le_mul_of_nonneg_left (hh_bd s (hsm.trans hm)) (Nat.cast_nonneg _))
                    (hd_bd (m - s) (le_trans (Nat.sub_le m s) hm))
                    (norm_nonneg _) (by positivity)
              _ = (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) * (C_h * C_d * ℓ ^ 2) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
              _ ≤ two_pow * (C_h * C_d * ℓ ^ 2) :=
                  mul_le_mul_of_nonneg_right (hchoose_sum m hm) (by positivity)
              _ = two_pow * C_h * C_d * ℓ ^ 2 := by ring
          have hℓ2_le : ℓ ^ 2 ≤ ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
            rw [← Real.rpow_natCast ℓ 2]
            exact rpow_le_rpow_of_le_one hℓ_pos hℓ_le1
              (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
          calc ‖f p₀‖ * ‖g p₀‖ * ‖iteratedFDerivWithin ℝ m _ (e j).target x₀‖
              ≤ (F_norm * G_norm) * (two_pow * C_h * C_d * ℓ ^ 2) :=
                mul_le_mul (mul_le_mul hfp0 hgp0 (norm_nonneg _) hF_nn)
                  (hmul.trans hsum_le) (norm_nonneg _) (by positivity)
            _ ≤ (F_norm * G_norm) * (two_pow * C_h * C_d * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
                gcongr
            _ = (two_pow * C_h * C_d) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by ring
        have hT2_bd : ‖iteratedFDerivWithin ℝ m T2 (e j).target x₀‖ ≤
            (two_pow * C_d * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
          have hsmul : iteratedFDerivWithin ℝ m T2 (e j).target x₀ =
              f p₀ • iteratedFDerivWithin ℝ m
                (fun x => inChart (e j) d_ℓ x * inChart (e j) (mollify e ψ φ ℓ δg) x) (e j).target x₀ := by
            have hT2_eq : T2 = f p₀ • fun x => inChart (e j) d_ℓ x * inChart (e j) (mollify e ψ φ ℓ δg) x := by
              ext x; simp [T2, smul_eq_mul]
            rw [hT2_eq]
            exact iteratedFDerivWithin_const_smul_apply
              (((hd_cd.mul (h_moll_cd δg hδg_cont)).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
              (e j).open_target.uniqueDiffOn hx₀_t
          rw [hsmul, norm_smul]
          have hmul := norm_iteratedFDerivWithin_mul_le hd_cd (h_moll_cd δg hδg_cont)
            (e j).open_target.uniqueDiffOn hx₀_t (n := m) (WithTop.coe_le_coe.mpr le_top)
          have hsum_le : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                ‖iteratedFDerivWithin ℝ s (inChart (e j) d_ℓ) (e j).target x₀‖ *
                ‖iteratedFDerivWithin ℝ (m - s) (inChart (e j) (mollify e ψ φ ℓ δg)) (e j).target x₀‖ ≤
              two_pow * C_d * C_f * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
            calc ∑ s ∈ Finset.range (m + 1), _
                ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * (C_d * ℓ ^ 2) *
                    (C_f * G_norm * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ))) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                  exact mul_le_mul
                    (mul_le_mul_of_nonneg_left (hd_bd s (hsm.trans hm)) (Nat.cast_nonneg _))
                    (hδg_bd (m - s) (le_trans (Nat.sub_le m s) hm))
                    (norm_nonneg _) (by positivity)
              _ ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                    (C_d * C_f * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hms_le : ((m - s : ℕ) : ℝ) ≤ (r : ℝ) := by
                    exact_mod_cast le_trans (Nat.sub_le m s) hm
                  have hpow : ℓ ^ 2 * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ)) ≤
                      ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
                    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ_pos]
                    exact rpow_le_rpow_of_le_one hℓ_pos hℓ_le1 (by push_cast; linarith)
                  have heq_t : (m.choose s : ℝ) * (C_d * ℓ ^ 2) *
                        (C_f * G_norm * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ))) =
                      (m.choose s : ℝ) * (C_d * C_f * G_norm *
                        (ℓ ^ 2 * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ)))) := by ring
                  rw [heq_t]
                  gcongr
              _ = (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) *
                    (C_d * C_f * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := (Finset.sum_mul _ _ _).symm
              _ ≤ two_pow * (C_d * C_f * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hchoose_sum m hm) (by positivity)
              _ = two_pow * C_d * C_f * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by ring
          calc ‖f p₀‖ * ‖iteratedFDerivWithin ℝ m _ (e j).target x₀‖
              ≤ F_norm * (two_pow * C_d * C_f * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
                mul_le_mul hfp0 (hmul.trans hsum_le) (norm_nonneg _) hF_nn
            _ = (two_pow * C_d * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by ring
        have hT3_bd : ‖iteratedFDerivWithin ℝ m T3 (e j).target x₀‖ ≤
            (two_pow * C_d * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
          have hsmul : iteratedFDerivWithin ℝ m T3 (e j).target x₀ =
              g p₀ • iteratedFDerivWithin ℝ m
                (fun x => inChart (e j) d_ℓ x * inChart (e j) (mollify e ψ φ ℓ δf) x) (e j).target x₀ := by
            have hT3_eq : T3 = g p₀ • fun x => inChart (e j) d_ℓ x * inChart (e j) (mollify e ψ φ ℓ δf) x := by
              ext x; simp [T3, smul_eq_mul]
            rw [hT3_eq]
            exact iteratedFDerivWithin_const_smul_apply
              (((hd_cd.mul (h_moll_cd δf hδf_cont)).of_le (WithTop.coe_le_coe.mpr le_top)) x₀ hx₀_t)
              (e j).open_target.uniqueDiffOn hx₀_t
          rw [hsmul, norm_smul]
          have hmul := norm_iteratedFDerivWithin_mul_le hd_cd (h_moll_cd δf hδf_cont)
            (e j).open_target.uniqueDiffOn hx₀_t (n := m) (WithTop.coe_le_coe.mpr le_top)
          have hsum_le : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                ‖iteratedFDerivWithin ℝ s (inChart (e j) d_ℓ) (e j).target x₀‖ *
                ‖iteratedFDerivWithin ℝ (m - s) (inChart (e j) (mollify e ψ φ ℓ δf)) (e j).target x₀‖ ≤
              two_pow * C_d * C_f * F_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
            calc ∑ s ∈ Finset.range (m + 1), _
                ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * (C_d * ℓ ^ 2) *
                    (C_f * F_norm * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ))) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                  exact mul_le_mul
                    (mul_le_mul_of_nonneg_left (hd_bd s (hsm.trans hm)) (Nat.cast_nonneg _))
                    (hδf_bd (m - s) (le_trans (Nat.sub_le m s) hm))
                    (norm_nonneg _) (by positivity)
              _ ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                    (C_d * C_f * F_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hms_le : ((m - s : ℕ) : ℝ) ≤ (r : ℝ) := by
                    exact_mod_cast le_trans (Nat.sub_le m s) hm
                  have hpow : ℓ ^ 2 * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ)) ≤
                      ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
                    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ_pos]
                    exact rpow_le_rpow_of_le_one hℓ_pos hℓ_le1 (by push_cast; linarith)
                  have heq_t : (m.choose s : ℝ) * (C_d * ℓ ^ 2) *
                        (C_f * F_norm * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ))) =
                      (m.choose s : ℝ) * (C_d * C_f * F_norm *
                        (ℓ ^ 2 * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ)))) := by ring
                  rw [heq_t]
                  gcongr
              _ = (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) *
                    (C_d * C_f * F_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := (Finset.sum_mul _ _ _).symm
              _ ≤ two_pow * (C_d * C_f * F_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hchoose_sum m hm) (by positivity)
              _ = two_pow * C_d * C_f * F_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by ring
          calc ‖g p₀‖ * ‖iteratedFDerivWithin ℝ m _ (e j).target x₀‖
              ≤ G_norm * (two_pow * C_d * C_f * F_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
                mul_le_mul hgp0 (hmul.trans hsum_le) (norm_nonneg _) hG_nn
            _ = (two_pow * C_d * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by ring
        have hT4_bd : ‖iteratedFDerivWithin ℝ m T4 (e j).target x₀‖ ≤
            C_fg * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
          calc ‖iteratedFDerivWithin ℝ m T4 (e j).target x₀‖
              ≤ C_fg * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (m : ℝ)) := hδfg_bd m hm
            _ ≤ C_fg * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (rpow_le_rpow_of_le_one hℓ_pos hℓ_le1 (by linarith)) (by positivity)
        have hT5_bd : ‖iteratedFDerivWithin ℝ m T5 (e j).target x₀‖ ≤
            (two_pow * C_f * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
          have hmul := norm_iteratedFDerivWithin_mul_le (h_moll_cd δf hδf_cont)
            (h_moll_cd δg hδg_cont) (e j).open_target.uniqueDiffOn hx₀_t (n := m)
            (WithTop.coe_le_coe.mpr le_top)
          refine hmul.trans ?_
          calc ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                  ‖iteratedFDerivWithin ℝ s (inChart (e j) (mollify e ψ φ ℓ δf)) (e j).target x₀‖ *
                  ‖iteratedFDerivWithin ℝ (m - s) (inChart (e j) (mollify e ψ φ ℓ δg)) (e j).target x₀‖
              ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                  (C_f * F_norm * ℓ ^ ((a : ℝ) - (s : ℝ))) *
                  (C_f * G_norm * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun s hs => ?_
                have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (hδf_bd s (hsm.trans hm)) (Nat.cast_nonneg _))
                  (hδg_bd (m - s) (le_trans (Nat.sub_le m s) hm))
                  (norm_nonneg _) (by positivity)
            _ ≤ ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
                  (C_f * C_f * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
                refine Finset.sum_le_sum fun s hs => ?_
                have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                have hpow : ℓ ^ ((a : ℝ) - (s : ℝ)) * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ)) ≤
                    ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
                  rw [← Real.rpow_add hℓ_pos]
                  have hms : (s : ℝ) + ((m - s : ℕ) : ℝ) = (m : ℝ) := by
                    exact_mod_cast Nat.add_sub_of_le hsm
                  exact rpow_le_rpow_of_le_one hℓ_pos hℓ_le1 (by linarith)
                have heq_t : (m.choose s : ℝ) *
                      (C_f * F_norm * ℓ ^ ((a : ℝ) - (s : ℝ))) *
                      (C_f * G_norm * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ))) =
                    (m.choose s : ℝ) * (C_f * C_f * F_norm * G_norm *
                      (ℓ ^ ((a : ℝ) - (s : ℝ)) * ℓ ^ ((a : ℝ) - ((m - s : ℕ) : ℝ)))) := by ring
                rw [heq_t]
                gcongr
            _ = (∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ)) *
                  (C_f * C_f * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ two_pow * (C_f * C_f * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
                mul_le_mul_of_nonneg_right (hchoose_sum m hm) (by positivity)
            _ = (two_pow * C_f * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by ring
        rw [hsub_t, hadd4, hadd3, hadd2]
        have htri : ‖iteratedFDerivWithin ℝ m T1 (e j).target x₀ +
              iteratedFDerivWithin ℝ m T2 (e j).target x₀ +
              iteratedFDerivWithin ℝ m T3 (e j).target x₀ +
              iteratedFDerivWithin ℝ m T4 (e j).target x₀ -
              iteratedFDerivWithin ℝ m T5 (e j).target x₀‖ ≤
            ‖iteratedFDerivWithin ℝ m T1 (e j).target x₀‖ +
            ‖iteratedFDerivWithin ℝ m T2 (e j).target x₀‖ +
            ‖iteratedFDerivWithin ℝ m T3 (e j).target x₀‖ +
            ‖iteratedFDerivWithin ℝ m T4 (e j).target x₀‖ +
            ‖iteratedFDerivWithin ℝ m T5 (e j).target x₀‖ := by
          calc _ ≤ ‖iteratedFDerivWithin ℝ m T1 (e j).target x₀ +
                    iteratedFDerivWithin ℝ m T2 (e j).target x₀ +
                    iteratedFDerivWithin ℝ m T3 (e j).target x₀ +
                    iteratedFDerivWithin ℝ m T4 (e j).target x₀‖ +
                  ‖iteratedFDerivWithin ℝ m T5 (e j).target x₀‖ := norm_sub_le _ _
            _ ≤ ‖iteratedFDerivWithin ℝ m T1 (e j).target x₀ +
                    iteratedFDerivWithin ℝ m T2 (e j).target x₀ +
                    iteratedFDerivWithin ℝ m T3 (e j).target x₀‖ +
                  ‖iteratedFDerivWithin ℝ m T4 (e j).target x₀‖ +
                  ‖iteratedFDerivWithin ℝ m T5 (e j).target x₀‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ ‖iteratedFDerivWithin ℝ m T1 (e j).target x₀ +
                    iteratedFDerivWithin ℝ m T2 (e j).target x₀‖ +
                  ‖iteratedFDerivWithin ℝ m T3 (e j).target x₀‖ +
                  ‖iteratedFDerivWithin ℝ m T4 (e j).target x₀‖ +
                  ‖iteratedFDerivWithin ℝ m T5 (e j).target x₀‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
        refine htri.trans ?_
        have hsum5 : (two_pow * C_h * C_d) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) +
            (two_pow * C_d * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) +
            (two_pow * C_d * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) +
            C_fg * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) +
            (two_pow * C_f * C_f) * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) =
            C_u * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
          simp only [C_u]; ring
        linarith
      -- Finally multiply by inChart (e j) (ψ j)
      have hlp_eq : EqOn (localPiece e ψ j u)
          (fun x => inChart (e j) (ψ j) x * inChart (e j) u x) (e j).target := by
        intro x hx; simp [localPiece, inChart, indicator_of_mem hx]
      rw [← iteratedFDerivWithin_of_isOpen k (e j).open_target hx₀_t,
          iteratedFDerivWithin_congr hlp_eq hx₀_t]
      have hmul := norm_iteratedFDerivWithin_mul_le
        (contDiff_inChart_psi e ψ he hψ j).contDiffOn hu_cd
        (e j).open_target.uniqueDiffOn hx₀_t (n := k) (WithTop.coe_le_coe.mpr le_top)
      refine hmul.trans ?_
      calc ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) *
              ‖iteratedFDerivWithin ℝ s (inChart (e j) (ψ j)) (e j).target x₀‖ *
              ‖iteratedFDerivWithin ℝ (k - s) (inChart (e j) u) (e j).target x₀‖
          ≤ ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * Mψ *
              (C_u * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have hψ_s : ‖iteratedFDerivWithin ℝ s (inChart (e j) (ψ j)) (e j).target x₀‖ ≤ Mψ := by
              rw [iteratedFDerivWithin_of_isOpen s (e j).open_target hx₀_t]
              exact hMψ_bd j s (by omega) x₀
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hψ_s (Nat.cast_nonneg _))
              (hu_bd (k - s) (le_trans (Nat.sub_le k s) hkr))
              (norm_nonneg _) (by positivity)
        _ = (∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ)) *
              (Mψ * C_u * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
        _ ≤ two_pow * (Mψ * C_u * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
            mul_le_mul_of_nonneg_right (hchoose_sum k hkr) (by positivity)
        _ = C_piece * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ)) := by
            simp only [C_piece]; ring
    · -- x₀ ∉ eK j: localPiece vanishes on (eK j)ᶜ
      have hmem : (eK j)ᶜ ∈ 𝓝 x₀ := (heK_compact j).isClosed.isOpen_compl.mem_nhds hx₀
      have heq0 : localPiece e ψ j u =ᶠ[𝓝 x₀] (fun _ => (0 : ℝ)) := by
        filter_upwards [hmem] with y hy
        by_contra hne
        exact hy (tsupport_localPiece_subset e ψ hψ j u (subset_closure hne))
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq0 k).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ k (fun _ : E n => (0 : ℝ)) x₀ = 0 := by
        cases k with
        | zero => ext; simp
        | succ k => simp
      rw [h0, norm_zero]
      positivity
  -- Step 7: Combine into crNormM
  unfold crNormM
  have hcard : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (C_piece * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) =
      ENNReal.ofReal (C_tot * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) := by
    rw [show (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal Nι by simp [Nι],
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [C_tot]; ring
  calc ∑ j : ι, crNorm r (localPiece e ψ j (fun p =>
          mollify e ψ φ ℓ (fun q => f q * g q) p -
            mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p))
      ≤ ∑ _j : ι, ENNReal.ofReal (C_piece * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) *
          holderNormM e ψ a f * holderNormM e ψ a g := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold crNorm
        refine iSup_le fun k => iSup_le fun hkr => iSup_le fun x₀ => ?_
        have hle := h_chart_bound j k hkr x₀
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖iteratedFDeriv ℝ k
              (localPiece e ψ j fun p => mollify e ψ φ ℓ (fun q => f q * g q) p -
                mollify e ψ φ ℓ f p * mollify e ψ φ ℓ g p) x₀‖
            ≤ ENNReal.ofReal (C_piece * F_norm * G_norm * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) :=
              ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal ((C_piece * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) * F_norm * G_norm) := by
              congr 1; ring
          _ = ENNReal.ofReal (C_piece * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) *
              ENNReal.ofReal F_norm * ENNReal.ofReal G_norm := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (C_piece * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) *
              holderNormM e ψ a f * holderNormM e ψ a g := by
              rw [ENNReal.ofReal_toReal hf_ne, ENNReal.ofReal_toReal hg_ne]
    _ = (Fintype.card ι : ℝ≥0∞) *
          (ENNReal.ofReal (C_piece * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) *
            holderNormM e ψ a f * holderNormM e ψ a g) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (C_tot * ℓ ^ (2 * (a : ℝ) - (r : ℝ))) *
          holderNormM e ψ a f * holderNormM e ψ a g := by
        rw [← hcard]; ring

end MainTheorem

end OMA.P_mo_101134

theorem OMA.rootSolution_mo_101134 : type_of% @OMA.S_mo_101134.main :=
  OMA.P_mo_101134.main_proof

-- Step proof (proverF2s for @YevhenDiachenko0): the copied root theorem, which holds for every order r.
theorem OMA.solution : OMA.R_mo_101134_R1.H2 := by
  intro n M _ _ _ _ _ ι _ e ψ he hψ φ hφ a ha0 ha1 r _
  exact OMA.rootSolution_mo_101134 n M ι e ψ he hψ φ hφ a ha0 ha1 r
