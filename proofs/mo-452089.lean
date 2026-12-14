import OMAStatements.S_mo_452089
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace OMA.S_mo_452089

/-! ### Section 1: Algebraic Properties of the Frame and Rotation Flow -/

private def sqSum (x : R4) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma mem_unitSphere3_iff (x : R4) : x ∈ unitSphere3 ↔ sqSum x = 1 := Iff.rfl

private def frameLM (a : Fin 3) : R4 →ₗ[ℝ] R4 where
  toFun := frameVec a
  map_add' x y := by
    fin_cases a <;> ext j <;> fin_cases j <;> dsimp [frameVec] <;> ring
  map_smul' c x := by
    fin_cases a <;> ext j <;> fin_cases j <;> dsimp [frameVec] <;> ring

private noncomputable def frameCLM (a : Fin 3) : R4 →L[ℝ] R4 :=
  (frameLM a).toContinuousLinearMap

private lemma frameCLM_apply (a : Fin 3) (x : R4) : frameCLM a x = frameVec a x := rfl

private lemma frameVec_invol (a : Fin 3) (x : R4) : frameVec a (frameVec a x) = -x := by
  fin_cases a <;> ext j <;> fin_cases j <;> simp [frameVec]

private lemma frameVec_comm_01 (x : R4) :
    frameVec 1 (frameVec 0 x) - frameVec 0 (frameVec 1 x) = (2 : ℝ) • frameVec 2 x := by
  ext j; fin_cases j <;> simp [frameVec] <;> ring

private lemma frameVec_comm_12 (x : R4) :
    frameVec 2 (frameVec 1 x) - frameVec 1 (frameVec 2 x) = (2 : ℝ) • frameVec 0 x := by
  ext j; fin_cases j <;> simp [frameVec] <;> ring

private lemma frameVec_comm_20 (x : R4) :
    frameVec 0 (frameVec 2 x) - frameVec 2 (frameVec 0 x) = (2 : ℝ) • frameVec 1 x := by
  ext j; fin_cases j <;> simp [frameVec] <;> ring

private noncomputable def rotLM (a : Fin 3) (t : ℝ) : R4 →ₗ[ℝ] R4 :=
  Real.cos t • LinearMap.id + Real.sin t • frameLM a

private lemma rotLM_apply (a : Fin 3) (t : ℝ) (x : R4) :
    rotLM a t x = Real.cos t • x + Real.sin t • frameVec a x := rfl

private lemma rotLM_zero (a : Fin 3) (x : R4) : rotLM a 0 x = x := by
  simp [rotLM_apply]

private lemma rotLM_sqSum (a : Fin 3) (t : ℝ) (x : R4) :
    sqSum (rotLM a t x) = sqSum x := by
  have hcs := Real.cos_sq_add_sin_sq t
  fin_cases a <;>
  · dsimp [sqSum, rotLM_apply, frameVec]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma rotLM_mem_unitSphere3 {a : Fin 3} {t : ℝ} {x : R4} (hx : x ∈ unitSphere3) :
    rotLM a t x ∈ unitSphere3 := by
  rw [mem_unitSphere3_iff] at hx ⊢
  rw [rotLM_sqSum, hx]

private lemma rotLM_comp_neg (a : Fin 3) (t : ℝ) (x : R4) :
    rotLM a (-t) (rotLM a t x) = x := by
  have hcs := Real.cos_sq_add_sin_sq t
  have hstep : rotLM a (-t) (rotLM a t x) =
      Real.cos t • (Real.cos t • x + Real.sin t • frameVec a x) +
      (-Real.sin t) • (Real.cos t • frameVec a x + Real.sin t • (-x)) := by
    rw [rotLM_apply, rotLM_apply, Real.cos_neg, Real.sin_neg]
    congr 2
    change frameCLM a (Real.cos t • x + Real.sin t • frameVec a x) = _
    rw [map_add, map_smul, map_smul, frameCLM_apply, frameCLM_apply, frameVec_invol]
  rw [hstep]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (x j) * hcs

private lemma rotLM_neg_comp (a : Fin 3) (t : ℝ) (x : R4) :
    rotLM a t (rotLM a (-t) x) = x := by
  simpa using rotLM_comp_neg a (-t) x

private lemma rotLM_bijective (a : Fin 3) (t : ℝ) : Function.Bijective (rotLM a t) := by
  refine ⟨fun x y h => ?_, fun y => ⟨rotLM a (-t) y, rotLM_neg_comp a t y⟩⟩
  have := congrArg (rotLM a (-t)) h
  simpa [rotLM_comp_neg] using this

private lemma rotLM_det (a : Fin 3) (t : ℝ) : LinearMap.det (rotLM a t) = 1 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
  have hcs := Real.cos_sq_add_sin_sq t
  fin_cases a <;>
  · rw [Matrix.det_succ_row_zero]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      rotLM_apply, frameVec, Fin.succAbove]
    linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2 + 1) * hcs

private lemma rotLM_measurePreserving (a : Fin 3) (t : ℝ) :
    MeasurePreserving (rotLM a t) volume volume := by
  refine ⟨(rotLM a t).toContinuousLinearMap.continuous.measurable, ?_⟩
  have hdet : LinearMap.det (rotLM a t) ≠ 0 := by rw [rotLM_det]; norm_num
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  rw [rotLM_det] at hmap
  simpa using hmap

private lemma hasDerivAt_rotLM (a : Fin 3) (x : R4) (t : ℝ) :
    HasDerivAt (fun s => rotLM a s x) (frameVec a (rotLM a t x)) t := by
  have h1 : HasDerivAt (fun s => Real.cos s • x) ((-Real.sin t) • x) t :=
    (Real.hasDerivAt_cos t).smul_const x
  have h2 : HasDerivAt (fun s => Real.sin s • frameVec a x) (Real.cos t • frameVec a x) t :=
    (Real.hasDerivAt_sin t).smul_const (frameVec a x)
  have hsum := h1.add h2
  have heq : (-Real.sin t) • x + Real.cos t • frameVec a x = frameVec a (rotLM a t x) := by
    fin_cases a <;> ext j <;> fin_cases j <;> dsimp [rotLM_apply, frameVec] <;> ring
  rw [← heq]
  exact hsum

/-! ### Section 2: Calculus Properties of `frameDeriv` -/

private lemma contDiff_frameDeriv {a : Fin 3} {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (frameDeriv a f) := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hv : ContDiff ℝ ⊤ (fun x : R4 => frameCLM a x) := (frameCLM a).contDiff
  exact hfd.clm_apply hv

private lemma frameDeriv_add {a : Fin 3} {f g : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (x : R4) :
    frameDeriv a (fun y => f y + g y) x = frameDeriv a f x + frameDeriv a g x := by
  unfold frameDeriv
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma frameDeriv_sub {a : Fin 3} {f g : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (x : R4) :
    frameDeriv a (fun y => f y - g y) x = frameDeriv a f x - frameDeriv a g x := by
  unfold frameDeriv
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma frameDeriv_neg {a : Fin 3} (f : R4 → ℝ) (x : R4) :
    frameDeriv a (fun y => -f y) x = -frameDeriv a f x := by
  unfold frameDeriv
  rw [fderiv_fun_neg]
  rfl

private lemma frameDeriv_const_mul {a : Fin 3} (c : ℝ) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : R4) :
    frameDeriv a (fun y => c * f y) x = c * frameDeriv a f x := by
  unfold frameDeriv
  rw [fderiv_const_mul (hf.differentiable (by simp) x)]
  rfl

private lemma frameDeriv_const (a : Fin 3) (c : ℝ) (x : R4) :
    frameDeriv a (fun _ => c) x = 0 := by
  unfold frameDeriv
  simp

private lemma frameDeriv_mul {a : Fin 3} {f g : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (x : R4) :
    frameDeriv a (fun y => f y * g y) x = frameDeriv a f x * g x + f x * frameDeriv a g x := by
  unfold frameDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [mul_comm]
  ring

private lemma frameDeriv_coord (a : Fin 3) (j : Fin 4) (x : R4) :
    frameDeriv a (fun y : R4 => y j) x = frameVec a x j := by
  unfold frameDeriv
  have h : HasFDerivAt (fun y : R4 => y j) (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma hasDerivAt_comp_rotLM {a : Fin 3} {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : R4) (t : ℝ) :
    HasDerivAt (fun s => f (rotLM a s x)) (frameDeriv a f (rotLM a t x)) t := by
  have h1 : HasFDerivAt f (fderiv ℝ f (rotLM a t x)) (rotLM a t x) :=
    (hf.differentiable (by simp) (rotLM a t x)).hasFDerivAt
  exact h1.comp_hasDerivAt t (hasDerivAt_rotLM a x t)

private lemma frameDeriv_congr_on_sphere {a : Fin 3} {f g : R4 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hfg : ∀ y ∈ unitSphere3, f y = g y) {x : R4} (hx : x ∈ unitSphere3) :
    frameDeriv a f x = frameDeriv a g x := by
  have h1 := hasDerivAt_comp_rotLM (a := a) hf x 0
  have h2 := hasDerivAt_comp_rotLM (a := a) hg x 0
  rw [rotLM_zero] at h1 h2
  have heq : (fun s => f (rotLM a s x)) = (fun s => g (rotLM a s x)) := by
    funext s
    exact hfg _ (rotLM_mem_unitSphere3 hx)
  rw [heq] at h1
  exact h1.unique h2

private lemma frameDeriv_comp_formula {a b : Fin 3} {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv a (frameDeriv b f) x =
      (fderiv ℝ (fderiv ℝ f) x (frameVec a x)) (frameVec b x) +
      fderiv ℝ f x (frameVec b (frameVec a x)) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ⊤) (by simp)).differentiable (by simp) x
  have hv : HasFDerivAt (fun y : R4 => frameCLM b y) (frameCLM b) x :=
    (frameCLM b).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : R4 => (fderiv ℝ f y) (frameCLM b y))
      ((fderiv ℝ f x).comp (frameCLM b) + (fderiv ℝ (fderiv ℝ f) x).flip (frameCLM b x)) x :=
    hfd.hasFDerivAt.clm_apply hv
  unfold frameDeriv
  have hfun : (fun y => fderiv ℝ f y (frameVec b y)) = (fun y => (fderiv ℝ f y) (frameCLM b y)) := rfl
  rw [hfun, hcomp.fderiv]
  simp [frameCLM_apply, add_comm]

private lemma frameDeriv_comm_sub {a b : Fin 3} {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv a (frameDeriv b f) x - frameDeriv b (frameDeriv a f) x =
      fderiv ℝ f x (frameVec b (frameVec a x) - frameVec a (frameVec b x)) := by
  rw [frameDeriv_comp_formula hf x, frameDeriv_comp_formula hf x]
  have hsymm := ((hf.contDiffAt (x := x)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).isSymmSndFDerivAt
    (by simp)
  have heq : (fderiv ℝ (fderiv ℝ f) x (frameVec a x)) (frameVec b x) =
      (fderiv ℝ (fderiv ℝ f) x (frameVec b x)) (frameVec a x) :=
    hsymm.eq (frameVec a x) (frameVec b x)
  rw [heq, map_sub]
  ring

private lemma frameDeriv_comm_01 {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv 0 (frameDeriv 1 f) x - frameDeriv 1 (frameDeriv 0 f) x = 2 * frameDeriv 2 f x := by
  rw [frameDeriv_comm_sub hf x, frameVec_comm_01, map_smul, smul_eq_mul]
  rfl

private lemma frameDeriv_comm_12 {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv 1 (frameDeriv 2 f) x - frameDeriv 2 (frameDeriv 1 f) x = 2 * frameDeriv 0 f x := by
  rw [frameDeriv_comm_sub hf x, frameVec_comm_12, map_smul, smul_eq_mul]
  rfl

private lemma frameDeriv_comm_20 {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv 2 (frameDeriv 0 f) x - frameDeriv 0 (frameDeriv 2 f) x = 2 * frameDeriv 1 f x := by
  rw [frameDeriv_comm_sub hf x, frameVec_comm_20, map_smul, smul_eq_mul]
  rfl

/-! ### Section 3: Explicit Eigenforms for Eigenvalues 3 and 4 -/

private def eigenForm3 : Form2 :=
  fun i x => match i with
  | 0 => -x 1
  | 1 => -x 2
  | 2 => -x 3

private lemma isSmooth_eigenForm3 : IsSmoothForm2 eigenForm3 := by
  intro i
  fin_cases i <;>
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) _).contDiff).neg

private lemma nonzero_eigenForm3 : NonzeroOnS3 eigenForm3 := by
  refine ⟨fun j => match j with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0, ?_, 0, ?_⟩
  · simp [unitSphere3]
  · simp [eigenForm3]

private lemma eigenForm3_isEigenvalue : IsEigenvalue2 3 := by
  refine ⟨eigenForm3, isSmooth_eigenForm3, nonzero_eigenForm3, ?_⟩
  have ef0 : eigenForm3 0 = fun y => -y 1 := rfl
  have ef1 : eigenForm3 1 = fun y => -y 2 := rfl
  have ef2 : eigenForm3 2 = fun y => -y 3 := rfl
  have hfun0 : d2 eigenForm3 = fun y => (-3 : ℝ) * y 0 := by
    funext y
    dsimp only [d2]
    rw [ef0, ef1, ef2, frameDeriv_neg, frameDeriv_neg, frameDeriv_neg,
      frameDeriv_coord, frameDeriv_coord, frameDeriv_coord]
    simp only [frameVec]
    ring
  have hfc0 : codiff2 eigenForm3 0 = fun _ => 0 := by
    funext y
    dsimp only [codiff2, d1]
    rw [ef0, ef1, ef2, frameDeriv_neg, frameDeriv_neg, frameDeriv_coord, frameDeriv_coord]
    simp only [frameVec]
    ring
  have hfc1 : codiff2 eigenForm3 1 = fun _ => 0 := by
    funext y
    dsimp only [codiff2, d1]
    rw [ef0, ef1, ef2, frameDeriv_neg, frameDeriv_neg, frameDeriv_coord, frameDeriv_coord]
    simp only [frameVec]
    ring
  have hfc2 : codiff2 eigenForm3 2 = fun _ => 0 := by
    funext y
    dsimp only [codiff2, d1]
    rw [ef0, ef1, ef2, frameDeriv_neg, frameDeriv_neg, frameDeriv_coord, frameDeriv_coord]
    simp only [frameVec]
    ring
  have hproj0 : ContDiff ℝ ⊤ (fun y : R4 => y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
  intro x _ i
  fin_cases i <;>
  · dsimp only [hodgeLaplacian2, codiff3, d0, d1]
    rw [hfun0, hfc0, hfc1, hfc2, frameDeriv_const, frameDeriv_const,
      frameDeriv_const_mul (-3) hproj0, frameDeriv_coord]
    simp only [frameVec, eigenForm3]
    ring

private def eigenForm4 : Form2 :=
  fun i _ => match i with
  | 0 => 1
  | 1 => 0
  | 2 => 0

private lemma isSmooth_eigenForm4 : IsSmoothForm2 eigenForm4 := by
  intro i
  fin_cases i <;> exact contDiff_const

private lemma nonzero_eigenForm4 : NonzeroOnS3 eigenForm4 := by
  refine ⟨fun j => match j with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0, ?_, 0, ?_⟩
  · simp [unitSphere3]
  · simp [eigenForm4]

private lemma closed_eigenForm4 : IsClosed2 eigenForm4 := by
  have ef0 : eigenForm4 0 = fun _ => 1 := rfl
  have ef1 : eigenForm4 1 = fun _ => 0 := rfl
  have ef2 : eigenForm4 2 = fun _ => 0 := rfl
  intro x _
  dsimp only [d2]
  rw [ef0, ef1, ef2, frameDeriv_const, frameDeriv_const, frameDeriv_const]
  ring

private lemma eigenForm4_isClosedEigenvalue : IsClosedEigenvalue2 4 := by
  refine ⟨eigenForm4, isSmooth_eigenForm4, nonzero_eigenForm4, closed_eigenForm4, ?_⟩
  have ef0 : eigenForm4 0 = fun _ => 1 := rfl
  have ef1 : eigenForm4 1 = fun _ => 0 := rfl
  have ef2 : eigenForm4 2 = fun _ => 0 := rfl
  have h0 : d2 eigenForm4 = fun _ => 0 := by
    funext y
    dsimp only [d2]
    rw [ef0, ef1, ef2, frameDeriv_const, frameDeriv_const, frameDeriv_const]
    ring
  have hc0 : codiff2 eigenForm4 0 = fun _ => -2 := by
    funext y
    dsimp only [codiff2, d1]
    rw [ef0, ef1, ef2, frameDeriv_const, frameDeriv_const]
    ring
  have hc1 : codiff2 eigenForm4 1 = fun _ => 0 := by
    funext y
    dsimp only [codiff2, d1]
    rw [ef0, ef1, ef2, frameDeriv_const, frameDeriv_const]
    ring
  have hc2 : codiff2 eigenForm4 2 = fun _ => 0 := by
    funext y
    dsimp only [codiff2, d1]
    rw [ef0, ef1, ef2, frameDeriv_const, frameDeriv_const]
    ring
  intro x _ i
  fin_cases i <;>
  · dsimp only [hodgeLaplacian2, codiff3, d0, d1]
    rw [h0, hc0, hc1, hc2, frameDeriv_const, frameDeriv_const, frameDeriv_const]
    simp only [eigenForm4]
    ring

/-! ### Section 4: SO(4)-Invariant Spherical Integral via the Annulus -/

private def annulus : Set R4 :=
  {x | (1 / 4 : ℝ) < sqSum x ∧ sqSum x < 1}

private def closedAnnulus : Set R4 :=
  {x | (1 / 4 : ℝ) ≤ sqSum x ∧ sqSum x ≤ 1}

private noncomputable def radProj (x : R4) : R4 :=
  (Real.sqrt (sqSum x))⁻¹ • x

private lemma continuous_sqSum : Continuous sqSum := by
  unfold sqSum
  fun_prop

private lemma isOpen_annulus : IsOpen annulus := by
  have h1 : IsOpen {x : R4 | (1 / 4 : ℝ) < sqSum x} :=
    isOpen_lt continuous_const continuous_sqSum
  have h2 : IsOpen {x : R4 | sqSum x < 1} :=
    isOpen_lt continuous_sqSum continuous_const
  exact h1.inter h2

private lemma isClosed_closedAnnulus : IsClosed closedAnnulus := by
  have h1 : IsClosed {x : R4 | (1 / 4 : ℝ) ≤ sqSum x} :=
    isClosed_le continuous_const continuous_sqSum
  have h2 : IsClosed {x : R4 | sqSum x ≤ 1} :=
    isClosed_le continuous_sqSum continuous_const
  exact h1.inter h2

private lemma annulus_subset_closedAnnulus : annulus ⊆ closedAnnulus := by
  intro x ⟨h1, h2⟩
  exact ⟨le_of_lt h1, le_of_lt h2⟩

private lemma isCompact_closedAnnulus : IsCompact closedAnnulus := by
  have hsub : closedAnnulus ⊆ Metric.closedBall (0 : R4) 1 := by
    intro x ⟨_, h2⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hsq : (x i) ^ 2 ≤ 1 := by
      have : (x i) ^ 2 ≤ sqSum x := by
        fin_cases i <;>
        · dsimp [sqSum]
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      linarith
    have habs : |x i| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hsq
    simpa [Real.norm_eq_abs] using habs
  exact (isCompact_closedBall (0 : R4) 1).of_isClosed_subset isClosed_closedAnnulus hsub

private lemma sqSum_pos_of_mem_closedAnnulus {x : R4} (hx : x ∈ closedAnnulus) :
    0 < sqSum x := by
  linarith [hx.1]

private lemma radProj_mem_unitSphere3 {x : R4} (hx : x ∈ closedAnnulus) :
    radProj x ∈ unitSphere3 := by
  have hpos : 0 < sqSum x := sqSum_pos_of_mem_closedAnnulus hx
  have hne : Real.sqrt (sqSum x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [mem_unitSphere3_iff]
  have hsq : Real.sqrt (sqSum x) ^ 2 = sqSum x := Real.sq_sqrt (le_of_lt hpos)
  have hcalc : sqSum (radProj x) = ((Real.sqrt (sqSum x)) ^ 2)⁻¹ * sqSum x := by
    dsimp only [sqSum, radProj, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcalc, hsq, inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma radProj_smul_pos {c : ℝ} (hc : 0 < c) {x : R4} (hx : x ∈ unitSphere3) :
    radProj (c • x) = x := by
  rw [mem_unitSphere3_iff] at hx
  have hsq : sqSum (c • x) = c ^ 2 := by
    dsimp [sqSum] at hx ⊢
    nlinarith
  dsimp [radProj]
  rw [hsq, Real.sqrt_sq (le_of_lt hc), smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]

private lemma radProj_rotLM (a : Fin 3) (t : ℝ) (x : R4) :
    radProj (rotLM a t x) = rotLM a t (radProj x) := by
  dsimp [radProj]
  rw [rotLM_sqSum, map_smul]

private lemma continuousOn_radProj : ContinuousOn radProj closedAnnulus := by
  have hinv : ContinuousOn (fun x : R4 => (Real.sqrt (sqSum x))⁻¹) closedAnnulus := by
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp continuous_sqSum).continuousOn ?_
    intro x hx
    exact ne_of_gt (Real.sqrt_pos.mpr (sqSum_pos_of_mem_closedAnnulus hx))
  exact hinv.smul continuousOn_id

private lemma rotLM_preimage_annulus (a : Fin 3) (t : ℝ) :
    (rotLM a t) ⁻¹' annulus = annulus := by
  ext x
  simp [annulus, rotLM_sqSum]

private noncomputable def sphInt (f : R4 → ℝ) : ℝ :=
  ∫ x in annulus, f (radProj x)

private lemma integrableOn_annulus_of_continuous {f : R4 → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f (radProj x)) annulus volume := by
  have hc : ContinuousOn (fun x => f (radProj x)) closedAnnulus :=
    hf.comp_continuousOn continuousOn_radProj
  exact (hc.integrableOn_compact isCompact_closedAnnulus).mono_set annulus_subset_closedAnnulus

private lemma sphInt_congr_on_sphere {f g : R4 → ℝ}
    (h : ∀ x ∈ unitSphere3, f x = g x) : sphInt f = sphInt g := by
  apply setIntegral_congr_fun isOpen_annulus.measurableSet
  intro x hx
  exact h _ (radProj_mem_unitSphere3 (annulus_subset_closedAnnulus hx))

private lemma sphInt_add {f g : R4 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sphInt (fun x => f x + g x) = sphInt f + sphInt g :=
  integral_add (integrableOn_annulus_of_continuous hf) (integrableOn_annulus_of_continuous hg)

private lemma sphInt_sub {f g : R4 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sphInt (fun x => f x - g x) = sphInt f - sphInt g :=
  integral_sub (integrableOn_annulus_of_continuous hf) (integrableOn_annulus_of_continuous hg)

private lemma sphInt_neg (f : R4 → ℝ) :
    sphInt (fun x => -f x) = -sphInt f :=
  integral_neg _

private lemma sphInt_const_mul (c : ℝ) (f : R4 → ℝ) :
    sphInt (fun x => c * f x) = c * sphInt f :=
  integral_const_mul c _

private lemma sphInt_nonneg {f : R4 → ℝ} (hf : ∀ x ∈ unitSphere3, 0 ≤ f x) :
    0 ≤ sphInt f := by
  apply setIntegral_nonneg isOpen_annulus.measurableSet
  intro x hx
  exact hf _ (radProj_mem_unitSphere3 (annulus_subset_closedAnnulus hx))

private lemma sphInt_mono {f g : R4 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x ∈ unitSphere3, f x ≤ g x) : sphInt f ≤ sphInt g := by
  have hsub : 0 ≤ sphInt (fun x => g x - f x) :=
    sphInt_nonneg (fun x hx => sub_nonneg.mpr (hfg x hx))
  rw [sphInt_sub hg hf] at hsub
  linarith

private lemma sphInt_pos {f : R4 → ℝ} (hf : Continuous f)
    (hnn : ∀ x ∈ unitSphere3, 0 ≤ f x) {x₀ : R4} (hx₀ : x₀ ∈ unitSphere3) (hpos : 0 < f x₀) :
    0 < sphInt f := by
  have hint := integrableOn_annulus_of_continuous hf
  have hae : 0 ≤ᵐ[volume.restrict annulus] (fun x => f (radProj x)) := by
    filter_upwards [ae_restrict_mem isOpen_annulus.measurableSet] with x hx
    exact hnn _ (radProj_mem_unitSphere3 (annulus_subset_closedAnnulus hx))
  rw [sphInt, setIntegral_pos_iff_support_of_nonneg_ae hae hint]
  set y₀ : R4 := (3 / 4 : ℝ) • x₀
  have hy₀_mem : y₀ ∈ annulus := by
    have hxsq : sqSum x₀ = 1 := hx₀
    have hysq : sqSum y₀ = 9 / 16 := by
      dsimp [sqSum, y₀] at hxsq ⊢
      nlinarith
    exact ⟨by rw [hysq]; norm_num, by rw [hysq]; norm_num⟩
  have hval : f (radProj y₀) = f x₀ := by
    rw [radProj_smul_pos (by norm_num : (0 : ℝ) < 3 / 4) hx₀]
  have hcont : ContinuousAt (fun x => f (radProj x)) y₀ := by
    have hcontOn : ContinuousOn (fun x => f (radProj x)) annulus :=
      (hf.comp_continuousOn continuousOn_radProj).mono annulus_subset_closedAnnulus
    exact hcontOn.continuousAt (isOpen_annulus.mem_nhds hy₀_mem)
  have hopen_supp : IsOpen (annulus ∩ {x | 0 < f (radProj x)}) := by
    have h1 : IsOpen {x : R4 | x ∈ annulus ∧ 0 < f (radProj x)} := by
      rw [isOpen_iff_mem_nhds]
      intro y ⟨hyA, hypos⟩
      have hcy : ContinuousAt (fun x => f (radProj x)) y :=
        ((hf.comp_continuousOn continuousOn_radProj).mono annulus_subset_closedAnnulus).continuousAt
          (isOpen_annulus.mem_nhds hyA)
      exact Filter.inter_mem (isOpen_annulus.mem_nhds hyA)
        (hcy.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hypos))
    exact h1
  have hne : (annulus ∩ {x | 0 < f (radProj x)}).Nonempty :=
    ⟨y₀, hy₀_mem, by show 0 < f (radProj y₀); rw [hval]; exact hpos⟩
  have hsub : annulus ∩ {x | 0 < f (radProj x)} ⊆ Function.support (fun x => f (radProj x)) ∩ annulus := by
    intro x ⟨hxA, hxpos⟩
    exact ⟨ne_of_gt hxpos, hxA⟩
  exact lt_of_lt_of_le (hopen_supp.measure_pos volume hne) (measure_mono hsub)

private lemma sphInt_rot_invariant (a : Fin 3) (t : ℝ) (f : R4 → ℝ) :
    sphInt (fun x => f (rotLM a t x)) = sphInt f := by
  have hmp := rotLM_measurePreserving a t
  have hemb : MeasurableEmbedding (rotLM a t) := by
    let hhomeo : Homeomorph R4 R4 :=
      { toFun := rotLM a t
        invFun := rotLM a (-t)
        left_inv := rotLM_comp_neg a t
        right_inv := rotLM_neg_comp a t
        continuous_toFun := (rotLM a t).toContinuousLinearMap.continuous
        continuous_invFun := (rotLM a (-t)).toContinuousLinearMap.continuous }
    exact hhomeo.measurableEmbedding
  have hpre := hmp.setIntegral_preimage_emb hemb (fun y => f (radProj y)) annulus
  rw [rotLM_preimage_annulus] at hpre
  simpa [sphInt, radProj_rotLM] using hpre

private lemma sphInt_frameDeriv_eq_zero {a : Fin 3} {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    sphInt (frameDeriv a f) = 0 := by
  set μ : Measure R4 := volume.restrict annulus
  set F : ℝ → R4 → ℝ := fun t x => f (rotLM a t (radProj x))
  set F' : ℝ → R4 → ℝ := fun t x => frameDeriv a f (rotLM a t (radProj x))
  have hrot_cont : Continuous (fun p : ℝ × R4 => rotLM a p.1 p.2) := by
    have : (fun p : ℝ × R4 => rotLM a p.1 p.2) =
        (fun p : ℝ × R4 => Real.cos p.1 • p.2 + Real.sin p.1 • frameCLM a p.2) := rfl
    rw [this]
    fun_prop
  have hF'_contOn : ContinuousOn (fun p : ℝ × R4 => ‖F' p.1 p.2‖)
      (Set.Icc (-1 : ℝ) 1 ×ˢ closedAnnulus) := by
    have hfd_cont : Continuous (frameDeriv a f) := (contDiff_frameDeriv hf).continuous
    have hcomp : ContinuousOn (fun p : ℝ × R4 => rotLM a p.1 (radProj p.2))
        (Set.Icc (-1 : ℝ) 1 ×ˢ closedAnnulus) :=
      hrot_cont.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_radProj.comp continuousOn_snd (fun _ hp => hp.2)))
    exact (continuous_norm.comp hfd_cont).comp_continuousOn hcomp
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ closedAnnulus) :=
    isCompact_Icc.prod isCompact_closedAnnulus
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_contOn
  have hC_bound : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ x ∈ annulus, ‖F' t x‖ ≤ C := by
    intro t ht x hx
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hle := hC (t, x) ⟨htI, annulus_subset_closedAnnulus hx⟩
    simpa [Real.norm_eq_abs, abs_norm] using hle
  have hμ_fin : volume annulus < ⊤ :=
    lt_of_le_of_lt (measure_mono annulus_subset_closedAnnulus) isCompact_closedAnnulus.measure_lt_top
  have hbound_int : Integrable (fun _ : R4 => C) μ := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, hμ_fin]⟩
    exact integrable_const C
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    have hc : Continuous (fun y => f (rotLM a t y)) :=
      hf.continuous.comp (rotLM a t).toContinuousLinearMap.continuous
    exact (integrableOn_annulus_of_continuous hc).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    have h0 : F 0 = fun x => f (radProj x) := by funext x; simp [F, rotLM_zero]
    rw [h0]
    exact integrableOn_annulus_of_continuous hf.continuous
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have h0 : F' 0 = fun x => frameDeriv a f (radProj x) := by funext x; simp [F', rotLM_zero]
    rw [h0]
    exact (integrableOn_annulus_of_continuous (contDiff_frameDeriv hf).continuous).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ C := by
    filter_upwards [ae_restrict_mem isOpen_annulus.measurableSet] with x hx
    intro t ht
    exact hC_bound t ht x hx
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s => F s x) (F' t x) t := by
    filter_upwards with x t _
    exact hasDerivAt_comp_rotLM hf (radProj x) t
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hconst : (fun t => ∫ x, F t x ∂μ) = fun _ => sphInt f := by
    funext t
    exact sphInt_rot_invariant a t f
  rw [hconst] at hderiv
  have h0_eq : (∫ x, F' 0 x ∂μ) = sphInt (frameDeriv a f) := by
    simp [F', μ, sphInt, rotLM_zero]
  rw [h0_eq] at hderiv
  exact hderiv.2.unique (hasDerivAt_const (0 : ℝ) (sphInt f))

private lemma sphInt_ibp {a : Fin 3} {f g : R4 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    sphInt (fun x => frameDeriv a f x * g x) = -sphInt (fun x => f x * frameDeriv a g x) := by
  have h0 : sphInt (frameDeriv a (fun y => f y * g y)) = 0 :=
    sphInt_frameDeriv_eq_zero (hf.mul hg)
  have hmul : frameDeriv a (fun y => f y * g y) =
      fun x => frameDeriv a f x * g x + f x * frameDeriv a g x := by
    funext x
    exact frameDeriv_mul hf hg x
  have hc1 : Continuous (fun x => frameDeriv a f x * g x) :=
    (contDiff_frameDeriv hf).continuous.mul hg.continuous
  have hc2 : Continuous (fun x => f x * frameDeriv a g x) :=
    hf.continuous.mul (contDiff_frameDeriv hg).continuous
  rw [hmul, sphInt_add hc1 hc2] at h0
  linarith

/-! ### Section 5: Scalar Laplacian, Bochner Identities, and Eigenvalue Lower Bounds -/

private noncomputable def scalLap (f : R4 → ℝ) (x : R4) : ℝ :=
  -(frameDeriv 0 (frameDeriv 0 f) x + frameDeriv 1 (frameDeriv 1 f) x +
    frameDeriv 2 (frameDeriv 2 f) x)

private lemma contDiff_scalLap {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (scalLap f) := by
  unfold scalLap
  exact (((contDiff_frameDeriv (contDiff_frameDeriv hf)).add
    (contDiff_frameDeriv (contDiff_frameDeriv hf))).add
    (contDiff_frameDeriv (contDiff_frameDeriv hf))).neg

private lemma scalLap_comm_frameDeriv {a : Fin 3} {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    scalLap (frameDeriv a f) x = frameDeriv a (scalLap f) x := by
  have h0 := contDiff_frameDeriv (a := 0) hf
  have h1 := contDiff_frameDeriv (a := 1) hf
  have h2 := contDiff_frameDeriv (a := 2) hf
  have h00 := contDiff_frameDeriv (a := 0) h0
  have h11 := contDiff_frameDeriv (a := 1) h1
  have h22 := contDiff_frameDeriv (a := 2) h2
  unfold scalLap
  rw [frameDeriv_neg, frameDeriv_add (h00.add h11) h22, frameDeriv_add h00 h11]
  match a with
  | 0 =>
    have d1 : frameDeriv 1 (fun y => frameDeriv 0 (frameDeriv 1 f) y - frameDeriv 1 (frameDeriv 0 f) y) x =
        frameDeriv 1 (fun y => 2 * frameDeriv 2 f y) x := by
      congr 1; funext y; exact frameDeriv_comm_01 hf y
    rw [frameDeriv_sub (contDiff_frameDeriv h1) (contDiff_frameDeriv h0),
      frameDeriv_const_mul 2 h2] at d1
    have d2 : frameDeriv 2 (fun y => frameDeriv 2 (frameDeriv 0 f) y - frameDeriv 0 (frameDeriv 2 f) y) x =
        frameDeriv 2 (fun y => 2 * frameDeriv 1 f y) x := by
      congr 1; funext y; exact frameDeriv_comm_20 hf y
    rw [frameDeriv_sub (contDiff_frameDeriv h0) (contDiff_frameDeriv h2),
      frameDeriv_const_mul 2 h1] at d2
    have e1 := frameDeriv_comm_01 h1 x
    have e2 := frameDeriv_comm_20 h2 x
    linarith
  | 1 =>
    have d1 : frameDeriv 0 (fun y => frameDeriv 0 (frameDeriv 1 f) y - frameDeriv 1 (frameDeriv 0 f) y) x =
        frameDeriv 0 (fun y => 2 * frameDeriv 2 f y) x := by
      congr 1; funext y; exact frameDeriv_comm_01 hf y
    rw [frameDeriv_sub (contDiff_frameDeriv h1) (contDiff_frameDeriv h0),
      frameDeriv_const_mul 2 h2] at d1
    have d2 : frameDeriv 2 (fun y => frameDeriv 1 (frameDeriv 2 f) y - frameDeriv 2 (frameDeriv 1 f) y) x =
        frameDeriv 2 (fun y => 2 * frameDeriv 0 f y) x := by
      congr 1; funext y; exact frameDeriv_comm_12 hf y
    rw [frameDeriv_sub (contDiff_frameDeriv h2) (contDiff_frameDeriv h1),
      frameDeriv_const_mul 2 h0] at d2
    have e1 := frameDeriv_comm_01 h0 x
    have e2 := frameDeriv_comm_12 h2 x
    linarith
  | 2 =>
    have d1 : frameDeriv 0 (fun y => frameDeriv 2 (frameDeriv 0 f) y - frameDeriv 0 (frameDeriv 2 f) y) x =
        frameDeriv 0 (fun y => 2 * frameDeriv 1 f y) x := by
      congr 1; funext y; exact frameDeriv_comm_20 hf y
    rw [frameDeriv_sub (contDiff_frameDeriv h0) (contDiff_frameDeriv h2),
      frameDeriv_const_mul 2 h1] at d1
    have d2 : frameDeriv 1 (fun y => frameDeriv 1 (frameDeriv 2 f) y - frameDeriv 2 (frameDeriv 1 f) y) x =
        frameDeriv 1 (fun y => 2 * frameDeriv 0 f y) x := by
      congr 1; funext y; exact frameDeriv_comm_12 hf y
    rw [frameDeriv_sub (contDiff_frameDeriv h2) (contDiff_frameDeriv h1),
      frameDeriv_const_mul 2 h0] at d2
    have e1 := frameDeriv_comm_20 h0 x
    have e2 := frameDeriv_comm_12 h1 x
    linarith

private lemma contDiff_d1 {α : Form1} (hα : ∀ i : Fin 3, ContDiff ℝ ⊤ (α i)) (i : Fin 3) :
    ContDiff ℝ ⊤ (d1 α i) := by
  fin_cases i <;>
  · dsimp [d1]
    exact ((contDiff_frameDeriv (hα _)).sub (contDiff_frameDeriv (hα _))).sub
      (contDiff_const.mul (hα _))

private lemma contDiff_d2 {ω : Form2} (hω : IsSmoothForm2 ω) : ContDiff ℝ ⊤ (d2 ω) := by
  unfold d2
  exact ((contDiff_frameDeriv (hω 0)).add (contDiff_frameDeriv (hω 1))).add
    (contDiff_frameDeriv (hω 2))

private lemma contDiff_hodgeLaplacian2 {ω : Form2} (hω : IsSmoothForm2 ω) (i : Fin 3) :
    ContDiff ℝ ⊤ (hodgeLaplacian2 ω i) := by
  unfold hodgeLaplacian2 codiff3 d0
  exact (contDiff_frameDeriv (contDiff_d2 hω)).neg.add (contDiff_d1 (contDiff_d1 hω) i)

private lemma d2_d1_eq_zero {α : Form1} (hα : ∀ i : Fin 3, ContDiff ℝ ⊤ (α i)) (x : R4) :
    d2 (d1 α) x = 0 := by
  have h0 := hα 0
  have h1 := hα 1
  have h2 := hα 2
  unfold d2 d1
  rw [frameDeriv_sub ((contDiff_frameDeriv h2).sub (contDiff_frameDeriv h1)) (contDiff_const.mul h0),
    frameDeriv_sub (contDiff_frameDeriv h2) (contDiff_frameDeriv h1),
    frameDeriv_const_mul 2 h0,
    frameDeriv_sub ((contDiff_frameDeriv h0).sub (contDiff_frameDeriv h2)) (contDiff_const.mul h1),
    frameDeriv_sub (contDiff_frameDeriv h0) (contDiff_frameDeriv h2),
    frameDeriv_const_mul 2 h1,
    frameDeriv_sub ((contDiff_frameDeriv h1).sub (contDiff_frameDeriv h0)) (contDiff_const.mul h2),
    frameDeriv_sub (contDiff_frameDeriv h1) (contDiff_frameDeriv h0),
    frameDeriv_const_mul 2 h2]
  have c01 := frameDeriv_comm_01 h2 x
  have c12 := frameDeriv_comm_12 h0 x
  have c20 := frameDeriv_comm_20 h1 x
  linarith

private lemma d2_hodgeLaplacian2 {ω : Form2} (hω : IsSmoothForm2 ω) (x : R4) :
    d2 (hodgeLaplacian2 ω) x = scalLap (d2 ω) x := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ⊤ (codiff2 ω i) := contDiff_d1 hω
  have hd2 := contDiff_d2 hω
  have h0 : hodgeLaplacian2 ω 0 = fun y => -frameDeriv 0 (d2 ω) y + d1 (codiff2 ω) 0 y := rfl
  have h1 : hodgeLaplacian2 ω 1 = fun y => -frameDeriv 1 (d2 ω) y + d1 (codiff2 ω) 1 y := rfl
  have h2 : hodgeLaplacian2 ω 2 = fun y => -frameDeriv 2 (d2 ω) y + d1 (codiff2 ω) 2 y := rfl
  change frameDeriv 0 (hodgeLaplacian2 ω 0) x + frameDeriv 1 (hodgeLaplacian2 ω 1) x +
      frameDeriv 2 (hodgeLaplacian2 ω 2) x = scalLap (d2 ω) x
  rw [h0, h1, h2,
    frameDeriv_add (contDiff_frameDeriv hd2).neg (contDiff_d1 hc 0),
    frameDeriv_add (contDiff_frameDeriv hd2).neg (contDiff_d1 hc 1),
    frameDeriv_add (contDiff_frameDeriv hd2).neg (contDiff_d1 hc 2),
    frameDeriv_neg, frameDeriv_neg, frameDeriv_neg]
  have hz : frameDeriv 0 (d1 (codiff2 ω) 0) x + frameDeriv 1 (d1 (codiff2 ω) 1) x +
      frameDeriv 2 (d1 (codiff2 ω) 2) x = 0 := d2_d1_eq_zero hc x
  unfold scalLap
  linarith

private lemma hodgeLaplacian2_eq_0 {ω : Form2} (hω : IsSmoothForm2 ω) (x : R4) :
    hodgeLaplacian2 ω 0 x =
      scalLap (ω 0) x + 4 * ω 0 x - 2 * (frameDeriv 1 (ω 2) x - frameDeriv 2 (ω 1) x) := by
  have h0 := hω 0; have h1 := hω 1; have h2 := hω 2
  have h00 := contDiff_frameDeriv (a := 0) h0
  have h11 := contDiff_frameDeriv (a := 1) h1
  have h22 := contDiff_frameDeriv (a := 2) h2
  have h01 := contDiff_frameDeriv (a := 0) h1
  have h10 := contDiff_frameDeriv (a := 1) h0
  have h20 := contDiff_frameDeriv (a := 2) h0
  have h02 := contDiff_frameDeriv (a := 0) h2
  have hd2 : d2 ω = fun y => frameDeriv 0 (ω 0) y + frameDeriv 1 (ω 1) y + frameDeriv 2 (ω 2) y := rfl
  have hd1_2 : codiff2 ω 2 = fun y => frameDeriv 0 (ω 1) y - frameDeriv 1 (ω 0) y - 2 * ω 2 y := rfl
  have hd1_1 : codiff2 ω 1 = fun y => frameDeriv 2 (ω 0) y - frameDeriv 0 (ω 2) y - 2 * ω 1 y := rfl
  have hd1_0 : codiff2 ω 0 x = frameDeriv 1 (ω 2) x - frameDeriv 2 (ω 1) x - 2 * ω 0 x := rfl
  change -frameDeriv 0 (d2 ω) x +
      (frameDeriv 1 (codiff2 ω 2) x - frameDeriv 2 (codiff2 ω 1) x - 2 * codiff2 ω 0 x) = _
  rw [hd2, hd1_2, hd1_1, hd1_0,
    frameDeriv_add (h00.add h11) h22, frameDeriv_add h00 h11,
    frameDeriv_sub (h01.sub h10) (contDiff_const.mul h2), frameDeriv_sub h01 h10,
    frameDeriv_const_mul 2 h2,
    frameDeriv_sub (h20.sub h02) (contDiff_const.mul h1), frameDeriv_sub h20 h02,
    frameDeriv_const_mul 2 h1]
  have c01 := frameDeriv_comm_01 h1 x
  have c20 := frameDeriv_comm_20 h2 x
  unfold scalLap
  linarith

private lemma hodgeLaplacian2_eq_1 {ω : Form2} (hω : IsSmoothForm2 ω) (x : R4) :
    hodgeLaplacian2 ω 1 x =
      scalLap (ω 1) x + 4 * ω 1 x - 2 * (frameDeriv 2 (ω 0) x - frameDeriv 0 (ω 2) x) := by
  have h0 := hω 0; have h1 := hω 1; have h2 := hω 2
  have h00 := contDiff_frameDeriv (a := 0) h0
  have h11 := contDiff_frameDeriv (a := 1) h1
  have h22 := contDiff_frameDeriv (a := 2) h2
  have h12 := contDiff_frameDeriv (a := 1) h2
  have h21 := contDiff_frameDeriv (a := 2) h1
  have h01 := contDiff_frameDeriv (a := 0) h1
  have h10 := contDiff_frameDeriv (a := 1) h0
  have hd2 : d2 ω = fun y => frameDeriv 0 (ω 0) y + frameDeriv 1 (ω 1) y + frameDeriv 2 (ω 2) y := rfl
  have hd1_0 : codiff2 ω 0 = fun y => frameDeriv 1 (ω 2) y - frameDeriv 2 (ω 1) y - 2 * ω 0 y := rfl
  have hd1_2 : codiff2 ω 2 = fun y => frameDeriv 0 (ω 1) y - frameDeriv 1 (ω 0) y - 2 * ω 2 y := rfl
  have hd1_1 : codiff2 ω 1 x = frameDeriv 2 (ω 0) x - frameDeriv 0 (ω 2) x - 2 * ω 1 x := rfl
  change -frameDeriv 1 (d2 ω) x +
      (frameDeriv 2 (codiff2 ω 0) x - frameDeriv 0 (codiff2 ω 2) x - 2 * codiff2 ω 1 x) = _
  rw [hd2, hd1_0, hd1_2, hd1_1,
    frameDeriv_add (h00.add h11) h22, frameDeriv_add h00 h11,
    frameDeriv_sub (h12.sub h21) (contDiff_const.mul h0), frameDeriv_sub h12 h21,
    frameDeriv_const_mul 2 h0,
    frameDeriv_sub (h01.sub h10) (contDiff_const.mul h2), frameDeriv_sub h01 h10,
    frameDeriv_const_mul 2 h2]
  have c12 := frameDeriv_comm_12 h2 x
  have c01 := frameDeriv_comm_01 h0 x
  unfold scalLap
  linarith

private lemma hodgeLaplacian2_eq_2 {ω : Form2} (hω : IsSmoothForm2 ω) (x : R4) :
    hodgeLaplacian2 ω 2 x =
      scalLap (ω 2) x + 4 * ω 2 x - 2 * (frameDeriv 0 (ω 1) x - frameDeriv 1 (ω 0) x) := by
  have h0 := hω 0; have h1 := hω 1; have h2 := hω 2
  have h00 := contDiff_frameDeriv (a := 0) h0
  have h11 := contDiff_frameDeriv (a := 1) h1
  have h22 := contDiff_frameDeriv (a := 2) h2
  have h20 := contDiff_frameDeriv (a := 2) h0
  have h02 := contDiff_frameDeriv (a := 0) h2
  have h12 := contDiff_frameDeriv (a := 1) h2
  have h21 := contDiff_frameDeriv (a := 2) h1
  have hd2 : d2 ω = fun y => frameDeriv 0 (ω 0) y + frameDeriv 1 (ω 1) y + frameDeriv 2 (ω 2) y := rfl
  have hd1_1 : codiff2 ω 1 = fun y => frameDeriv 2 (ω 0) y - frameDeriv 0 (ω 2) y - 2 * ω 1 y := rfl
  have hd1_0 : codiff2 ω 0 = fun y => frameDeriv 1 (ω 2) y - frameDeriv 2 (ω 1) y - 2 * ω 0 y := rfl
  have hd1_2 : codiff2 ω 2 x = frameDeriv 0 (ω 1) x - frameDeriv 1 (ω 0) x - 2 * ω 2 x := rfl
  change -frameDeriv 2 (d2 ω) x +
      (frameDeriv 0 (codiff2 ω 1) x - frameDeriv 1 (codiff2 ω 0) x - 2 * codiff2 ω 2 x) = _
  rw [hd2, hd1_1, hd1_0, hd1_2,
    frameDeriv_add (h00.add h11) h22, frameDeriv_add h00 h11,
    frameDeriv_sub (h20.sub h02) (contDiff_const.mul h1), frameDeriv_sub h20 h02,
    frameDeriv_const_mul 2 h1,
    frameDeriv_sub (h12.sub h21) (contDiff_const.mul h0), frameDeriv_sub h12 h21,
    frameDeriv_const_mul 2 h0]
  have c20 := frameDeriv_comm_20 h0 x
  have c12 := frameDeriv_comm_12 h1 x
  unfold scalLap
  linarith

private lemma sphInt_grad_sq {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    sphInt (fun x => frameDeriv 0 f x ^ 2 + frameDeriv 1 f x ^ 2 + frameDeriv 2 f x ^ 2) =
      sphInt (fun x => f x * scalLap f x) := by
  have h0 := contDiff_frameDeriv (a := 0) hf
  have h1 := contDiff_frameDeriv (a := 1) hf
  have h2 := contDiff_frameDeriv (a := 2) hf
  have i0 := sphInt_ibp (a := 0) hf h0
  have i1 := sphInt_ibp (a := 1) hf h1
  have i2 := sphInt_ibp (a := 2) hf h2
  have hsq : ∀ (g : R4 → ℝ), (fun x => g x ^ 2) = (fun x => g x * g x) := fun _ => by
    funext x; ring
  have c0 : Continuous (fun x => frameDeriv 0 f x ^ 2) := h0.continuous.pow 2
  have c1 : Continuous (fun x => frameDeriv 1 f x ^ 2) := h1.continuous.pow 2
  have c2 : Continuous (fun x => frameDeriv 2 f x ^ 2) := h2.continuous.pow 2
  have c01 : Continuous (fun x => frameDeriv 0 f x ^ 2 + frameDeriv 1 f x ^ 2) := c0.add c1
  rw [sphInt_add c01 c2, sphInt_add c0 c1, hsq, hsq, hsq, i0, i1, i2]
  have hrhs : (fun x => f x * scalLap f x) =
      fun x => -(f x * frameDeriv 0 (frameDeriv 0 f) x +
        f x * frameDeriv 1 (frameDeriv 1 f) x +
        f x * frameDeriv 2 (frameDeriv 2 f) x) := by
    funext x; unfold scalLap; ring
  have r0 : Continuous (fun x => f x * frameDeriv 0 (frameDeriv 0 f) x) :=
    hf.continuous.mul (contDiff_frameDeriv h0).continuous
  have r1 : Continuous (fun x => f x * frameDeriv 1 (frameDeriv 1 f) x) :=
    hf.continuous.mul (contDiff_frameDeriv h1).continuous
  have r2 : Continuous (fun x => f x * frameDeriv 2 (frameDeriv 2 f) x) :=
    hf.continuous.mul (contDiff_frameDeriv h2).continuous
  have r01 : Continuous (fun x => f x * frameDeriv 0 (frameDeriv 0 f) x +
      f x * frameDeriv 1 (frameDeriv 1 f) x) := r0.add r1
  rw [hrhs, sphInt_neg, sphInt_add r01 r2, sphInt_add r0 r1]
  ring

private lemma sphInt_grad_sq_comm {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (b : Fin 3) :
    sphInt (fun x => frameDeriv 0 (frameDeriv b f) x ^ 2 +
      frameDeriv 1 (frameDeriv b f) x ^ 2 + frameDeriv 2 (frameDeriv b f) x ^ 2) =
      sphInt (fun x => frameDeriv b f x * frameDeriv b (scalLap f) x) := by
  have hb := contDiff_frameDeriv (a := b) hf
  rw [sphInt_grad_sq hb]
  congr 1; funext x
  rw [scalLap_comm_frameDeriv hf x]

/-! #### Lichnerowicz Lower Bound for the Scalar Laplacian on S^3 -/

private lemma lichnerowicz_scalar {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    3 * sphInt (fun x => f x * scalLap f x) ≤ sphInt (fun x => scalLap f x ^ 2) := by
  have h0 := contDiff_frameDeriv (a := 0) hf
  have h1 := contDiff_frameDeriv (a := 1) hf
  have h2 := contDiff_frameDeriv (a := 2) hf
  have h00 := contDiff_frameDeriv (a := 0) h0
  have h01 := contDiff_frameDeriv (a := 0) h1
  have h02 := contDiff_frameDeriv (a := 0) h2
  have h10 := contDiff_frameDeriv (a := 1) h0
  have h11 := contDiff_frameDeriv (a := 1) h1
  have h12 := contDiff_frameDeriv (a := 1) h2
  have h20 := contDiff_frameDeriv (a := 2) h0
  have h21 := contDiff_frameDeriv (a := 2) h1
  have h22 := contDiff_frameDeriv (a := 2) h2
  set H : R4 → ℝ := fun x =>
    frameDeriv 0 (frameDeriv 0 f) x ^ 2 +
    frameDeriv 1 (frameDeriv 1 f) x ^ 2 +
    frameDeriv 2 (frameDeriv 2 f) x ^ 2 +
    (frameDeriv 0 (frameDeriv 1 f) x - frameDeriv 2 f x) ^ 2 +
    (frameDeriv 1 (frameDeriv 0 f) x + frameDeriv 2 f x) ^ 2 +
    (frameDeriv 1 (frameDeriv 2 f) x - frameDeriv 0 f x) ^ 2 +
    (frameDeriv 2 (frameDeriv 1 f) x + frameDeriv 0 f x) ^ 2 +
    (frameDeriv 2 (frameDeriv 0 f) x - frameDeriv 1 f x) ^ 2 +
    (frameDeriv 0 (frameDeriv 2 f) x + frameDeriv 1 f x) ^ 2
  have hH_ge : ∀ x ∈ unitSphere3, scalLap f x ^ 2 ≤ 3 * H x := by
    intro x _
    dsimp [H, scalLap]
    nlinarith [sq_nonneg (frameDeriv 0 (frameDeriv 0 f) x - frameDeriv 1 (frameDeriv 1 f) x),
      sq_nonneg (frameDeriv 1 (frameDeriv 1 f) x - frameDeriv 2 (frameDeriv 2 f) x),
      sq_nonneg (frameDeriv 2 (frameDeriv 2 f) x - frameDeriv 0 (frameDeriv 0 f) x),
      sq_nonneg (frameDeriv 0 (frameDeriv 1 f) x - frameDeriv 2 f x),
      sq_nonneg (frameDeriv 1 (frameDeriv 0 f) x + frameDeriv 2 f x),
      sq_nonneg (frameDeriv 1 (frameDeriv 2 f) x - frameDeriv 0 f x),
      sq_nonneg (frameDeriv 2 (frameDeriv 1 f) x + frameDeriv 0 f x),
      sq_nonneg (frameDeriv 2 (frameDeriv 0 f) x - frameDeriv 1 f x),
      sq_nonneg (frameDeriv 0 (frameDeriv 2 f) x + frameDeriv 1 f x)]
  have hH_eq : ∀ x, H x =
      (frameDeriv 0 (frameDeriv 0 f) x ^ 2 + frameDeriv 1 (frameDeriv 0 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 0 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 1 f) x ^ 2 + frameDeriv 1 (frameDeriv 1 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 1 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 2 f) x ^ 2 + frameDeriv 1 (frameDeriv 2 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 2 f) x ^ 2) -
      2 * (frameDeriv 0 f x ^ 2 + frameDeriv 1 f x ^ 2 + frameDeriv 2 f x ^ 2) := by
    intro x
    have c01 := frameDeriv_comm_01 hf x
    have c12 := frameDeriv_comm_12 hf x
    have c20 := frameDeriv_comm_20 hf x
    dsimp [H]
    linear_combination (-2 * frameDeriv 2 f x) * c01 +
      (-2 * frameDeriv 0 f x) * c12 + (-2 * frameDeriv 1 f x) * c20
  have cG0 : Continuous (fun x => frameDeriv 0 (frameDeriv 0 f) x ^ 2 + frameDeriv 1 (frameDeriv 0 f) x ^ 2 +
      frameDeriv 2 (frameDeriv 0 f) x ^ 2) :=
    ((h00.continuous.pow 2).add (h10.continuous.pow 2)).add (h20.continuous.pow 2)
  have cG1 : Continuous (fun x => frameDeriv 0 (frameDeriv 1 f) x ^ 2 + frameDeriv 1 (frameDeriv 1 f) x ^ 2 +
      frameDeriv 2 (frameDeriv 1 f) x ^ 2) :=
    ((h01.continuous.pow 2).add (h11.continuous.pow 2)).add (h21.continuous.pow 2)
  have cG2 : Continuous (fun x => frameDeriv 0 (frameDeriv 2 f) x ^ 2 + frameDeriv 1 (frameDeriv 2 f) x ^ 2 +
      frameDeriv 2 (frameDeriv 2 f) x ^ 2) :=
    ((h02.continuous.pow 2).add (h12.continuous.pow 2)).add (h22.continuous.pow 2)
  have cG01 : Continuous (fun x =>
      (frameDeriv 0 (frameDeriv 0 f) x ^ 2 + frameDeriv 1 (frameDeriv 0 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 0 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 1 f) x ^ 2 + frameDeriv 1 (frameDeriv 1 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 1 f) x ^ 2)) := cG0.add cG1
  have cG012 : Continuous (fun x =>
      (frameDeriv 0 (frameDeriv 0 f) x ^ 2 + frameDeriv 1 (frameDeriv 0 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 0 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 1 f) x ^ 2 + frameDeriv 1 (frameDeriv 1 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 1 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 2 f) x ^ 2 + frameDeriv 1 (frameDeriv 2 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 2 f) x ^ 2)) := cG01.add cG2
  have cGrad2 : Continuous (fun x => 2 * (frameDeriv 0 f x ^ 2 + frameDeriv 1 f x ^ 2 + frameDeriv 2 f x ^ 2)) :=
    continuous_const.mul (((h0.continuous.pow 2).add (h1.continuous.pow 2)).add (h2.continuous.pow 2))
  have hH_fun : H = fun x =>
      (frameDeriv 0 (frameDeriv 0 f) x ^ 2 + frameDeriv 1 (frameDeriv 0 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 0 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 1 f) x ^ 2 + frameDeriv 1 (frameDeriv 1 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 1 f) x ^ 2) +
      (frameDeriv 0 (frameDeriv 2 f) x ^ 2 + frameDeriv 1 (frameDeriv 2 f) x ^ 2 +
        frameDeriv 2 (frameDeriv 2 f) x ^ 2) -
      2 * (frameDeriv 0 f x ^ 2 + frameDeriv 1 f x ^ 2 + frameDeriv 2 f x ^ 2) := funext hH_eq
  have hH_cont : Continuous H := by
    rw [hH_fun]
    exact cG012.sub cGrad2
  have hH_int : sphInt H =
      sphInt (fun x => scalLap f x ^ 2) - 2 * sphInt (fun x => f x * scalLap f x) := by
    rw [hH_fun,
      sphInt_sub cG012 cGrad2,
      sphInt_add cG01 cG2,
      sphInt_add cG0 cG1,
      sphInt_const_mul,
      sphInt_grad_sq_comm hf 0, sphInt_grad_sq_comm hf 1, sphInt_grad_sq_comm hf 2,
      sphInt_grad_sq hf]
    have hsl := contDiff_scalLap hf
    have ib0 := sphInt_ibp (a := 0) h0 hsl
    have ib1 := sphInt_ibp (a := 1) h1 hsl
    have ib2 := sphInt_ibp (a := 2) h2 hsl
    have hsl_sq : sphInt (fun x => frameDeriv 0 f x * frameDeriv 0 (scalLap f) x) +
        sphInt (fun x => frameDeriv 1 f x * frameDeriv 1 (scalLap f) x) +
        sphInt (fun x => frameDeriv 2 f x * frameDeriv 2 (scalLap f) x) =
        sphInt (fun x => scalLap f x ^ 2) := by
      have hsum : (fun x => scalLap f x ^ 2) =
          fun x => -(frameDeriv 0 (frameDeriv 0 f) x * scalLap f x +
            frameDeriv 1 (frameDeriv 1 f) x * scalLap f x +
            frameDeriv 2 (frameDeriv 2 f) x * scalLap f x) := by
        funext x; unfold scalLap; ring
      have s0 : Continuous (fun x => frameDeriv 0 (frameDeriv 0 f) x * scalLap f x) :=
        h00.continuous.mul hsl.continuous
      have s1 : Continuous (fun x => frameDeriv 1 (frameDeriv 1 f) x * scalLap f x) :=
        h11.continuous.mul hsl.continuous
      have s2 : Continuous (fun x => frameDeriv 2 (frameDeriv 2 f) x * scalLap f x) :=
        h22.continuous.mul hsl.continuous
      have s01 : Continuous (fun x => frameDeriv 0 (frameDeriv 0 f) x * scalLap f x +
          frameDeriv 1 (frameDeriv 1 f) x * scalLap f x) := s0.add s1
      rw [hsum, sphInt_neg, sphInt_add s01 s2, sphInt_add s0 s1, ib0, ib1, ib2]
      ring
    linarith
  have csl2 : Continuous (fun x => scalLap f x ^ 2) := (contDiff_scalLap hf).continuous.pow 2
  have c3H : Continuous (fun x => 3 * H x) := continuous_const.mul hH_cont
  have hle := sphInt_mono csl2 c3H hH_ge
  rw [sphInt_const_mul, hH_int] at hle
  linarith

/-! #### Bochner-Weitzenbock Identity for 2-Forms on S^3 -/

private lemma bochner_form2 {ω : Form2} (hω : IsSmoothForm2 ω) :
    let normSq : R4 → ℝ := fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2
    let lapDot : R4 → ℝ := fun x =>
      hodgeLaplacian2 ω 0 x * ω 0 x + hodgeLaplacian2 ω 1 x * ω 1 x +
      hodgeLaplacian2 ω 2 x * ω 2 x
    let codiffSq : R4 → ℝ := fun x =>
      codiff2 ω 0 x ^ 2 + codiff2 ω 1 x ^ 2 + codiff2 ω 2 x ^ 2
    2 * sphInt normSq ≤ sphInt lapDot ∧
    (1 / 2 : ℝ) * sphInt codiffSq + 2 * sphInt normSq ≤ sphInt lapDot := by
  intro normSq lapDot codiffSq
  have h0 := hω 0; have h1 := hω 1; have h2 := hω 2
  have h00 := contDiff_frameDeriv (a := 0) h0
  have h01 := contDiff_frameDeriv (a := 0) h1
  have h02 := contDiff_frameDeriv (a := 0) h2
  have h10 := contDiff_frameDeriv (a := 1) h0
  have h11 := contDiff_frameDeriv (a := 1) h1
  have h12 := contDiff_frameDeriv (a := 1) h2
  have h20 := contDiff_frameDeriv (a := 2) h0
  have h21 := contDiff_frameDeriv (a := 2) h1
  have h22 := contDiff_frameDeriv (a := 2) h2
  set M : R4 → ℝ := fun x =>
    frameDeriv 0 (ω 0) x ^ 2 + frameDeriv 1 (ω 1) x ^ 2 + frameDeriv 2 (ω 2) x ^ 2 +
    (frameDeriv 0 (ω 1) x - ω 2 x) ^ 2 + (frameDeriv 1 (ω 0) x + ω 2 x) ^ 2 +
    (frameDeriv 1 (ω 2) x - ω 0 x) ^ 2 + (frameDeriv 2 (ω 1) x + ω 0 x) ^ 2 +
    (frameDeriv 2 (ω 0) x - ω 1 x) ^ 2 + (frameDeriv 0 (ω 2) x + ω 1 x) ^ 2
  have hM_cont : Continuous M :=
    ((((((((h00.continuous.pow 2).add (h11.continuous.pow 2)).add (h22.continuous.pow 2)).add
      ((h01.continuous.sub h2.continuous).pow 2)).add
      ((h10.continuous.add h2.continuous).pow 2)).add
      ((h12.continuous.sub h0.continuous).pow 2)).add
      ((h21.continuous.add h0.continuous).pow 2)).add
      ((h20.continuous.sub h1.continuous).pow 2)).add
      ((h02.continuous.add h1.continuous).pow 2)
  have hM_nn : ∀ x ∈ unitSphere3, 0 ≤ M x := by
    intro x _
    dsimp [M]
    positivity
  have hM_codiff : ∀ x ∈ unitSphere3, (1 / 2 : ℝ) * codiffSq x ≤ M x := by
    intro x _
    dsimp [M, codiffSq, codiff2, d1]
    nlinarith [sq_nonneg (frameDeriv 0 (ω 0) x), sq_nonneg (frameDeriv 1 (ω 1) x),
      sq_nonneg (frameDeriv 2 (ω 2) x),
      sq_nonneg ((frameDeriv 1 (ω 2) x - ω 0 x) + (frameDeriv 2 (ω 1) x + ω 0 x)),
      sq_nonneg ((frameDeriv 2 (ω 0) x - ω 1 x) + (frameDeriv 0 (ω 2) x + ω 1 x)),
      sq_nonneg ((frameDeriv 0 (ω 1) x - ω 2 x) + (frameDeriv 1 (ω 0) x + ω 2 x))]
  have hM_int : sphInt M + 2 * sphInt normSq = sphInt lapDot := by
    have hM_exp : M = fun x =>
        (frameDeriv 0 (ω 0) x ^ 2 + frameDeriv 1 (ω 0) x ^ 2 + frameDeriv 2 (ω 0) x ^ 2) +
        (frameDeriv 0 (ω 1) x ^ 2 + frameDeriv 1 (ω 1) x ^ 2 + frameDeriv 2 (ω 1) x ^ 2) +
        (frameDeriv 0 (ω 2) x ^ 2 + frameDeriv 1 (ω 2) x ^ 2 + frameDeriv 2 (ω 2) x ^ 2) +
        2 * normSq x +
        (-2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x) +
         (-2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x)) +
         (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x))) := by
      funext x
      dsimp [M, normSq]
      ring
    have hlap_exp : lapDot = fun x =>
        (ω 0 x * scalLap (ω 0) x + ω 1 x * scalLap (ω 1) x + ω 2 x * scalLap (ω 2) x) +
        4 * normSq x +
        (-2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x) +
         (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x)) +
         (-2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x))) := by
      funext x
      dsimp [lapDot, normSq]
      rw [hodgeLaplacian2_eq_0 hω x, hodgeLaplacian2_eq_1 hω x, hodgeLaplacian2_eq_2 hω x]
      ring
    have hcross_eq :
        sphInt (fun x =>
          -2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x) +
          (-2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x)) +
          (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x))) =
        sphInt (fun x =>
          -2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x) +
          (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x)) +
          (-2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x))) := by
      congr 1; funext x; ring
    have cg0 : Continuous (fun x => frameDeriv 0 (ω 0) x ^ 2 + frameDeriv 1 (ω 0) x ^ 2 + frameDeriv 2 (ω 0) x ^ 2) :=
      ((h00.continuous.pow 2).add (h10.continuous.pow 2)).add (h20.continuous.pow 2)
    have cg1 : Continuous (fun x => frameDeriv 0 (ω 1) x ^ 2 + frameDeriv 1 (ω 1) x ^ 2 + frameDeriv 2 (ω 1) x ^ 2) :=
      ((h01.continuous.pow 2).add (h11.continuous.pow 2)).add (h21.continuous.pow 2)
    have cg2 : Continuous (fun x => frameDeriv 0 (ω 2) x ^ 2 + frameDeriv 1 (ω 2) x ^ 2 + frameDeriv 2 (ω 2) x ^ 2) :=
      ((h02.continuous.pow 2).add (h12.continuous.pow 2)).add (h22.continuous.pow 2)
    have cnorm : Continuous normSq :=
      ((h0.continuous.pow 2).add (h1.continuous.pow 2)).add (h2.continuous.pow 2)
    have ct0 : Continuous (fun x => -2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x)) :=
      (continuous_const.mul (h01.continuous.mul h2.continuous)).add
        (continuous_const.mul (h10.continuous.mul h2.continuous))
    have ct1 : Continuous (fun x => -2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x)) :=
      (continuous_const.mul (h12.continuous.mul h0.continuous)).add
        (continuous_const.mul (h21.continuous.mul h0.continuous))
    have ct2 : Continuous (fun x => -2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x)) :=
      (continuous_const.mul (h20.continuous.mul h1.continuous)).add
        (continuous_const.mul (h02.continuous.mul h1.continuous))
    have ccross1 : Continuous (fun x =>
        -2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x) +
        (-2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x)) +
        (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x))) :=
      (ct0.add ct1).add ct2
    have ccross2 : Continuous (fun x =>
        -2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x) +
        (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x)) +
        (-2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x))) :=
      (ct1.add ct2).add ct0
    have cs0 : Continuous (fun x => ω 0 x * scalLap (ω 0) x) :=
      h0.continuous.mul (contDiff_scalLap h0).continuous
    have cs1 : Continuous (fun x => ω 1 x * scalLap (ω 1) x) :=
      h1.continuous.mul (contDiff_scalLap h1).continuous
    have cs2 : Continuous (fun x => ω 2 x * scalLap (ω 2) x) :=
      h2.continuous.mul (contDiff_scalLap h2).continuous
    have cg01 : Continuous (fun x =>
        (frameDeriv 0 (ω 0) x ^ 2 + frameDeriv 1 (ω 0) x ^ 2 + frameDeriv 2 (ω 0) x ^ 2) +
        (frameDeriv 0 (ω 1) x ^ 2 + frameDeriv 1 (ω 1) x ^ 2 + frameDeriv 2 (ω 1) x ^ 2)) :=
      cg0.add cg1
    have cg012 : Continuous (fun x =>
        (frameDeriv 0 (ω 0) x ^ 2 + frameDeriv 1 (ω 0) x ^ 2 + frameDeriv 2 (ω 0) x ^ 2) +
        (frameDeriv 0 (ω 1) x ^ 2 + frameDeriv 1 (ω 1) x ^ 2 + frameDeriv 2 (ω 1) x ^ 2) +
        (frameDeriv 0 (ω 2) x ^ 2 + frameDeriv 1 (ω 2) x ^ 2 + frameDeriv 2 (ω 2) x ^ 2)) :=
      cg01.add cg2
    have cnorm2 : Continuous (fun x => 2 * normSq x) := continuous_const.mul cnorm
    have cg0122 : Continuous (fun x =>
        (frameDeriv 0 (ω 0) x ^ 2 + frameDeriv 1 (ω 0) x ^ 2 + frameDeriv 2 (ω 0) x ^ 2) +
        (frameDeriv 0 (ω 1) x ^ 2 + frameDeriv 1 (ω 1) x ^ 2 + frameDeriv 2 (ω 1) x ^ 2) +
        (frameDeriv 0 (ω 2) x ^ 2 + frameDeriv 1 (ω 2) x ^ 2 + frameDeriv 2 (ω 2) x ^ 2) +
        2 * normSq x) := cg012.add cnorm2
    have hM_lhs : sphInt M =
        sphInt (fun x => ω 0 x * scalLap (ω 0) x) + sphInt (fun x => ω 1 x * scalLap (ω 1) x) +
        sphInt (fun x => ω 2 x * scalLap (ω 2) x) + 2 * sphInt normSq +
        sphInt (fun x =>
          -2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x) +
          (-2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x)) +
          (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x))) := by
      rw [hM_exp,
        sphInt_add cg0122 ccross1,
        sphInt_add cg012 cnorm2,
        sphInt_add cg01 cg2,
        sphInt_add cg0 cg1,
        sphInt_const_mul,
        sphInt_grad_sq h0, sphInt_grad_sq h1, sphInt_grad_sq h2]
    have cs01 : Continuous (fun x => ω 0 x * scalLap (ω 0) x + ω 1 x * scalLap (ω 1) x) :=
      cs0.add cs1
    have cs012 : Continuous (fun x => ω 0 x * scalLap (ω 0) x + ω 1 x * scalLap (ω 1) x +
        ω 2 x * scalLap (ω 2) x) := cs01.add cs2
    have cnorm4 : Continuous (fun x => 4 * normSq x) := continuous_const.mul cnorm
    have cs0124 : Continuous (fun x => ω 0 x * scalLap (ω 0) x + ω 1 x * scalLap (ω 1) x +
        ω 2 x * scalLap (ω 2) x + 4 * normSq x) := cs012.add cnorm4
    have hlap_rhs : sphInt lapDot =
        sphInt (fun x => ω 0 x * scalLap (ω 0) x) + sphInt (fun x => ω 1 x * scalLap (ω 1) x) +
        sphInt (fun x => ω 2 x * scalLap (ω 2) x) + 4 * sphInt normSq +
        sphInt (fun x =>
          -2 * (frameDeriv 1 (ω 2) x * ω 0 x) + 2 * (frameDeriv 2 (ω 1) x * ω 0 x) +
          (-2 * (frameDeriv 2 (ω 0) x * ω 1 x) + 2 * (frameDeriv 0 (ω 2) x * ω 1 x)) +
          (-2 * (frameDeriv 0 (ω 1) x * ω 2 x) + 2 * (frameDeriv 1 (ω 0) x * ω 2 x))) := by
      rw [hlap_exp,
        sphInt_add cs0124 ccross2,
        sphInt_add cs012 cnorm4,
        sphInt_add cs01 cs2,
        sphInt_add cs0 cs1,
        sphInt_const_mul]
    rw [hM_lhs, hlap_rhs, hcross_eq]
    ring
  refine ⟨?_, ?_⟩
  · have hnn := sphInt_nonneg hM_nn
    linarith
  · have hcodiff_cont : Continuous (fun x => (1 / 2 : ℝ) * codiffSq x) :=
      continuous_const.mul
        ((((contDiff_d1 hω 0).continuous.pow 2).add ((contDiff_d1 hω 1).continuous.pow 2)).add
          ((contDiff_d1 hω 2).continuous.pow 2))
    have hle := sphInt_mono hcodiff_cont hM_cont hM_codiff
    rw [sphInt_const_mul] at hle
    linarith

private lemma sphInt_codiff2_sq {ω : Form2} (hω : IsSmoothForm2 ω) :
    sphInt (fun x => codiff2 ω 0 x ^ 2 + codiff2 ω 1 x ^ 2 + codiff2 ω 2 x ^ 2) =
      sphInt (fun x => d1 (codiff2 ω) 0 x * ω 0 x + d1 (codiff2 ω) 1 x * ω 1 x +
        d1 (codiff2 ω) 2 x * ω 2 x) := by
  have h0 := hω 0; have h1 := hω 1; have h2 := hω 2
  have hc0 : ContDiff ℝ ⊤ (codiff2 ω 0) := contDiff_d1 hω 0
  have hc1 : ContDiff ℝ ⊤ (codiff2 ω 1) := contDiff_d1 hω 1
  have hc2 : ContDiff ℝ ⊤ (codiff2 ω 2) := contDiff_d1 hω 2
  have i1 := sphInt_ibp (a := 1) hc2 h0
  have i2 := sphInt_ibp (a := 2) hc1 h0
  have i3 := sphInt_ibp (a := 2) hc0 h1
  have i4 := sphInt_ibp (a := 0) hc2 h1
  have i5 := sphInt_ibp (a := 0) hc1 h2
  have i6 := sphInt_ibp (a := 1) hc0 h2
  have hlhs : (fun x => codiff2 ω 0 x ^ 2 + codiff2 ω 1 x ^ 2 + codiff2 ω 2 x ^ 2) =
      fun x =>
        (codiff2 ω 0 x * frameDeriv 1 (ω 2) x - codiff2 ω 0 x * frameDeriv 2 (ω 1) x -
          2 * (codiff2 ω 0 x * ω 0 x)) +
        (codiff2 ω 1 x * frameDeriv 2 (ω 0) x - codiff2 ω 1 x * frameDeriv 0 (ω 2) x -
          2 * (codiff2 ω 1 x * ω 1 x)) +
        (codiff2 ω 2 x * frameDeriv 0 (ω 1) x - codiff2 ω 2 x * frameDeriv 1 (ω 0) x -
          2 * (codiff2 ω 2 x * ω 2 x)) := by
    funext x
    have e0 : codiff2 ω 0 x = frameDeriv 1 (ω 2) x - frameDeriv 2 (ω 1) x - 2 * ω 0 x := rfl
    have e1 : codiff2 ω 1 x = frameDeriv 2 (ω 0) x - frameDeriv 0 (ω 2) x - 2 * ω 1 x := rfl
    have e2 : codiff2 ω 2 x = frameDeriv 0 (ω 1) x - frameDeriv 1 (ω 0) x - 2 * ω 2 x := rfl
    calc codiff2 ω 0 x ^ 2 + codiff2 ω 1 x ^ 2 + codiff2 ω 2 x ^ 2
        = codiff2 ω 0 x * codiff2 ω 0 x + codiff2 ω 1 x * codiff2 ω 1 x +
          codiff2 ω 2 x * codiff2 ω 2 x := by ring
      _ = codiff2 ω 0 x * (frameDeriv 1 (ω 2) x - frameDeriv 2 (ω 1) x - 2 * ω 0 x) +
          codiff2 ω 1 x * (frameDeriv 2 (ω 0) x - frameDeriv 0 (ω 2) x - 2 * ω 1 x) +
          codiff2 ω 2 x * (frameDeriv 0 (ω 1) x - frameDeriv 1 (ω 0) x - 2 * ω 2 x) := by
          rw [← e0, ← e1, ← e2]
      _ = _ := by ring
  have hrhs : (fun x => d1 (codiff2 ω) 0 x * ω 0 x + d1 (codiff2 ω) 1 x * ω 1 x +
        d1 (codiff2 ω) 2 x * ω 2 x) =
      fun x =>
        (frameDeriv 1 (codiff2 ω 2) x * ω 0 x - frameDeriv 2 (codiff2 ω 1) x * ω 0 x -
          2 * (codiff2 ω 0 x * ω 0 x)) +
        (frameDeriv 2 (codiff2 ω 0) x * ω 1 x - frameDeriv 0 (codiff2 ω 2) x * ω 1 x -
          2 * (codiff2 ω 1 x * ω 1 x)) +
        (frameDeriv 0 (codiff2 ω 1) x * ω 2 x - frameDeriv 1 (codiff2 ω 0) x * ω 2 x -
          2 * (codiff2 ω 2 x * ω 2 x)) := by
    funext x
    dsimp [d1]
    ring
  have l0a : Continuous (fun x => codiff2 ω 0 x * frameDeriv 1 (ω 2) x) :=
    hc0.continuous.mul (contDiff_frameDeriv h2).continuous
  have l0b : Continuous (fun x => codiff2 ω 0 x * frameDeriv 2 (ω 1) x) :=
    hc0.continuous.mul (contDiff_frameDeriv h1).continuous
  have l0c : Continuous (fun x => 2 * (codiff2 ω 0 x * ω 0 x)) :=
    continuous_const.mul (hc0.continuous.mul h0.continuous)
  have l1a : Continuous (fun x => codiff2 ω 1 x * frameDeriv 2 (ω 0) x) :=
    hc1.continuous.mul (contDiff_frameDeriv h0).continuous
  have l1b : Continuous (fun x => codiff2 ω 1 x * frameDeriv 0 (ω 2) x) :=
    hc1.continuous.mul (contDiff_frameDeriv h2).continuous
  have l1c : Continuous (fun x => 2 * (codiff2 ω 1 x * ω 1 x)) :=
    continuous_const.mul (hc1.continuous.mul h1.continuous)
  have l2a : Continuous (fun x => codiff2 ω 2 x * frameDeriv 0 (ω 1) x) :=
    hc2.continuous.mul (contDiff_frameDeriv h1).continuous
  have l2b : Continuous (fun x => codiff2 ω 2 x * frameDeriv 1 (ω 0) x) :=
    hc2.continuous.mul (contDiff_frameDeriv h0).continuous
  have l2c : Continuous (fun x => 2 * (codiff2 ω 2 x * ω 2 x)) :=
    continuous_const.mul (hc2.continuous.mul h2.continuous)
  have r0a : Continuous (fun x => frameDeriv 1 (codiff2 ω 2) x * ω 0 x) :=
    (contDiff_frameDeriv hc2).continuous.mul h0.continuous
  have r0b : Continuous (fun x => frameDeriv 2 (codiff2 ω 1) x * ω 0 x) :=
    (contDiff_frameDeriv hc1).continuous.mul h0.continuous
  have r1a : Continuous (fun x => frameDeriv 2 (codiff2 ω 0) x * ω 1 x) :=
    (contDiff_frameDeriv hc0).continuous.mul h1.continuous
  have r1b : Continuous (fun x => frameDeriv 0 (codiff2 ω 2) x * ω 1 x) :=
    (contDiff_frameDeriv hc2).continuous.mul h1.continuous
  have r2a : Continuous (fun x => frameDeriv 0 (codiff2 ω 1) x * ω 2 x) :=
    (contDiff_frameDeriv hc1).continuous.mul h2.continuous
  have r2b : Continuous (fun x => frameDeriv 1 (codiff2 ω 0) x * ω 2 x) :=
    (contDiff_frameDeriv hc0).continuous.mul h2.continuous
  have l0ab : Continuous (fun x => codiff2 ω 0 x * frameDeriv 1 (ω 2) x - codiff2 ω 0 x * frameDeriv 2 (ω 1) x) := l0a.sub l0b
  have l0abc : Continuous (fun x => codiff2 ω 0 x * frameDeriv 1 (ω 2) x - codiff2 ω 0 x * frameDeriv 2 (ω 1) x - 2 * (codiff2 ω 0 x * ω 0 x)) := l0ab.sub l0c
  have l1ab : Continuous (fun x => codiff2 ω 1 x * frameDeriv 2 (ω 0) x - codiff2 ω 1 x * frameDeriv 0 (ω 2) x) := l1a.sub l1b
  have l1abc : Continuous (fun x => codiff2 ω 1 x * frameDeriv 2 (ω 0) x - codiff2 ω 1 x * frameDeriv 0 (ω 2) x - 2 * (codiff2 ω 1 x * ω 1 x)) := l1ab.sub l1c
  have l2ab : Continuous (fun x => codiff2 ω 2 x * frameDeriv 0 (ω 1) x - codiff2 ω 2 x * frameDeriv 1 (ω 0) x) := l2a.sub l2b
  have l2abc : Continuous (fun x => codiff2 ω 2 x * frameDeriv 0 (ω 1) x - codiff2 ω 2 x * frameDeriv 1 (ω 0) x - 2 * (codiff2 ω 2 x * ω 2 x)) := l2ab.sub l2c
  have l01 : Continuous (fun x => (codiff2 ω 0 x * frameDeriv 1 (ω 2) x - codiff2 ω 0 x * frameDeriv 2 (ω 1) x - 2 * (codiff2 ω 0 x * ω 0 x)) + (codiff2 ω 1 x * frameDeriv 2 (ω 0) x - codiff2 ω 1 x * frameDeriv 0 (ω 2) x - 2 * (codiff2 ω 1 x * ω 1 x))) := l0abc.add l1abc
  have r0ab : Continuous (fun x => frameDeriv 1 (codiff2 ω 2) x * ω 0 x - frameDeriv 2 (codiff2 ω 1) x * ω 0 x) := r0a.sub r0b
  have r0abc : Continuous (fun x => frameDeriv 1 (codiff2 ω 2) x * ω 0 x - frameDeriv 2 (codiff2 ω 1) x * ω 0 x - 2 * (codiff2 ω 0 x * ω 0 x)) := r0ab.sub l0c
  have r1ab : Continuous (fun x => frameDeriv 2 (codiff2 ω 0) x * ω 1 x - frameDeriv 0 (codiff2 ω 2) x * ω 1 x) := r1a.sub r1b
  have r1abc : Continuous (fun x => frameDeriv 2 (codiff2 ω 0) x * ω 1 x - frameDeriv 0 (codiff2 ω 2) x * ω 1 x - 2 * (codiff2 ω 1 x * ω 1 x)) := r1ab.sub l1c
  have r2ab : Continuous (fun x => frameDeriv 0 (codiff2 ω 1) x * ω 2 x - frameDeriv 1 (codiff2 ω 0) x * ω 2 x) := r2a.sub r2b
  have r2abc : Continuous (fun x => frameDeriv 0 (codiff2 ω 1) x * ω 2 x - frameDeriv 1 (codiff2 ω 0) x * ω 2 x - 2 * (codiff2 ω 2 x * ω 2 x)) := r2ab.sub l2c
  have r01 : Continuous (fun x => (frameDeriv 1 (codiff2 ω 2) x * ω 0 x - frameDeriv 2 (codiff2 ω 1) x * ω 0 x - 2 * (codiff2 ω 0 x * ω 0 x)) + (frameDeriv 2 (codiff2 ω 0) x * ω 1 x - frameDeriv 0 (codiff2 ω 2) x * ω 1 x - 2 * (codiff2 ω 1 x * ω 1 x))) := r0abc.add r1abc
  rw [hlhs, hrhs,
    sphInt_add l01 l2abc, sphInt_add l0abc l1abc,
    sphInt_sub l0ab l0c, sphInt_sub l0a l0b,
    sphInt_sub l1ab l1c, sphInt_sub l1a l1b,
    sphInt_sub l2ab l2c, sphInt_sub l2a l2b,
    sphInt_add r01 r2abc, sphInt_add r0abc r1abc,
    sphInt_sub r0ab l0c, sphInt_sub r0a r0b,
    sphInt_sub r1ab l1c, sphInt_sub r1a r1b,
    sphInt_sub r2ab l2c, sphInt_sub r2a r2b,
    i1, i2, i3, i4, i5, i6]
  ring

private lemma eigenvalue_closed_ge_four {lam : ℝ} (h : IsClosedEigenvalue2 lam) : 4 ≤ lam := by
  rcases h with ⟨ω, hω, ⟨x₀, hx₀, i₀, hi₀⟩, hclosed, heig⟩
  have hnorm_cont : Continuous (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) :=
    (((hω 0).continuous.pow 2).add ((hω 1).continuous.pow 2)).add ((hω 2).continuous.pow 2)
  have hnorm_pos : 0 < sphInt (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) := by
    apply sphInt_pos hnorm_cont (fun x _ => by positivity) hx₀
    match i₀, hi₀ with
    | 0, hi => nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (ω 1 x₀), sq_nonneg (ω 2 x₀)]
    | 1, hi => nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (ω 0 x₀), sq_nonneg (ω 2 x₀)]
    | 2, hi => nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (ω 0 x₀), sq_nonneg (ω 1 x₀)]
  have hlap_eq : sphInt (fun x => hodgeLaplacian2 ω 0 x * ω 0 x + hodgeLaplacian2 ω 1 x * ω 1 x +
      hodgeLaplacian2 ω 2 x * ω 2 x) =
      lam * sphInt (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) := by
    rw [← sphInt_const_mul]
    apply sphInt_congr_on_sphere
    intro x hx
    rw [heig x hx 0, heig x hx 1, heig x hx 2]
    ring
  have hcodiff_eq : sphInt (fun x => codiff2 ω 0 x ^ 2 + codiff2 ω 1 x ^ 2 + codiff2 ω 2 x ^ 2) =
      lam * sphInt (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) := by
    rw [sphInt_codiff2_sq hω, ← sphInt_const_mul]
    apply sphInt_congr_on_sphere
    intro x hx
    have hd2_zero : ∀ i : Fin 3, codiff3 (d2 ω) i x = 0 := by
      intro i
      unfold codiff3 d0
      have hfd := frameDeriv_congr_on_sphere (a := i) (contDiff_d2 hω) contDiff_const
        (fun y hy => hclosed y hy) hx
      rw [hfd, frameDeriv_const, neg_zero]
    have e0 : d1 (codiff2 ω) 0 x = lam * ω 0 x := by
      have := heig x hx 0; unfold hodgeLaplacian2 at this; rw [hd2_zero 0, zero_add] at this; exact this
    have e1 : d1 (codiff2 ω) 1 x = lam * ω 1 x := by
      have := heig x hx 1; unfold hodgeLaplacian2 at this; rw [hd2_zero 1, zero_add] at this; exact this
    have e2 : d1 (codiff2 ω) 2 x = lam * ω 2 x := by
      have := heig x hx 2; unfold hodgeLaplacian2 at this; rw [hd2_zero 2, zero_add] at this; exact this
    rw [e0, e1, e2]
    ring
  have hboch := (bochner_form2 hω).2
  rw [hlap_eq, hcodiff_eq] at hboch
  nlinarith

private lemma eigenvalue_ge_three {lam : ℝ} (h : IsEigenvalue2 lam) : 3 ≤ lam := by
  rcases h with ⟨ω, hω, hnz, heig⟩
  by_cases hclosed : IsClosed2 ω
  · have h4 := eigenvalue_closed_ge_four ⟨ω, hω, hnz, hclosed, heig⟩
    linarith
  · unfold IsClosed2 at hclosed
    push Not at hclosed
    rcases hclosed with ⟨x₁, hx₁, hd2_ne⟩
    rcases hnz with ⟨x₀, hx₀, i₀, hi₀⟩
    have hnorm_cont : Continuous (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) :=
      (((hω 0).continuous.pow 2).add ((hω 1).continuous.pow 2)).add ((hω 2).continuous.pow 2)
    have hnorm_pos : 0 < sphInt (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) := by
      apply sphInt_pos hnorm_cont (fun x _ => by positivity) hx₀
      match i₀, hi₀ with
      | 0, hi => nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (ω 1 x₀), sq_nonneg (ω 2 x₀)]
      | 1, hi => nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (ω 0 x₀), sq_nonneg (ω 2 x₀)]
      | 2, hi => nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (ω 0 x₀), sq_nonneg (ω 1 x₀)]
    have hlap_eq : sphInt (fun x => hodgeLaplacian2 ω 0 x * ω 0 x + hodgeLaplacian2 ω 1 x * ω 1 x +
        hodgeLaplacian2 ω 2 x * ω 2 x) =
        lam * sphInt (fun x => ω 0 x ^ 2 + ω 1 x ^ 2 + ω 2 x ^ 2) := by
      rw [← sphInt_const_mul]
      apply sphInt_congr_on_sphere
      intro x hx
      rw [heig x hx 0, heig x hx 1, heig x hx 2]
      ring
    have hlam_ge_two : 2 ≤ lam := by
      have hboch := (bochner_form2 hω).1
      rw [hlap_eq] at hboch
      nlinarith
    have hlam_pos : 0 < lam := by linarith
    set f : R4 → ℝ := d2 ω
    have hf : ContDiff ℝ ⊤ f := contDiff_d2 hω
    have hf_pos : 0 < sphInt (fun x => f x ^ 2) :=
      sphInt_pos (hf.continuous.pow 2) (fun x _ => sq_nonneg _) hx₁ (sq_pos_of_ne_zero hd2_ne)
    have hf_eig : ∀ x ∈ unitSphere3, scalLap f x = lam * f x := by
      intro x hx
      rw [← d2_hodgeLaplacian2 hω x]
      unfold d2
      have e0 := frameDeriv_congr_on_sphere (a := 0) (contDiff_hodgeLaplacian2 hω 0)
        (contDiff_const.mul (hω 0)) (fun y hy => heig y hy 0) hx
      have e1 := frameDeriv_congr_on_sphere (a := 1) (contDiff_hodgeLaplacian2 hω 1)
        (contDiff_const.mul (hω 1)) (fun y hy => heig y hy 1) hx
      have e2 := frameDeriv_congr_on_sphere (a := 2) (contDiff_hodgeLaplacian2 hω 2)
        (contDiff_const.mul (hω 2)) (fun y hy => heig y hy 2) hx
      rw [e0, e1, e2, frameDeriv_const_mul lam (hω 0), frameDeriv_const_mul lam (hω 1),
        frameDeriv_const_mul lam (hω 2)]
      dsimp [f, d2]
      ring
    have hlich := lichnerowicz_scalar hf
    have h1 : sphInt (fun x => f x * scalLap f x) = lam * sphInt (fun x => f x ^ 2) := by
      rw [← sphInt_const_mul]
      apply sphInt_congr_on_sphere
      intro x hx
      rw [hf_eig x hx]
      ring
    have h2 : sphInt (fun x => scalLap f x ^ 2) = lam ^ 2 * sphInt (fun x => f x ^ 2) := by
      rw [← sphInt_const_mul]
      apply sphInt_congr_on_sphere
      intro x hx
      rw [hf_eig x hx]
      ring
    rw [h1, h2] at hlich
    have hprod : 0 < lam * sphInt (fun x => f x ^ 2) := mul_pos hlam_pos hf_pos
    nlinarith

end OMA.S_mo_452089

theorem OMA.solution : type_of% @OMA.S_mo_452089.main := by
  exact ⟨⟨OMA.S_mo_452089.eigenForm3_isEigenvalue,
          fun _ h => OMA.S_mo_452089.eigenvalue_ge_three h⟩,
         ⟨OMA.S_mo_452089.eigenForm4_isClosedEigenvalue,
          fun _ h => OMA.S_mo_452089.eigenvalue_closed_ge_four h⟩⟩
