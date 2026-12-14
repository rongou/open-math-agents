import OMAStatements.S_mo_452089
import Mathlib

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_452089_R1

open OMA.S_mo_452089
open scoped BigOperators
open MeasureTheory

/-- Constant frame coefficients and Hodge stars of differentials of ambient linear functions. -/
def H1 : Prop :=
  (∀ c : Fin 3 → ℝ, c ≠ 0 →
    IsSmoothForm2 (fun i _ => c i) ∧ NonzeroOnS3 (fun i _ => c i) ∧
    IsClosed2 (fun i _ => c i) ∧
    ∀ x ∈ unitSphere3, ∀ i, hodgeLaplacian2 (fun j _ => c j) i x = 4 * c i) ∧
  (∀ l : R4 →L[ℝ] ℝ, l ≠ 0 →
    IsSmoothForm2 (d0 l) ∧ NonzeroOnS3 (d0 l) ∧
    ∀ x ∈ unitSphere3, ∀ i, hodgeLaplacian2 (d0 l) i x = 3 * d0 l i x)

/-- Scalar integration by parts and the mean-zero Poincaré inequality for sphere integration.
The positivity clause asks that integration detect smooth functions nonzero on the sphere. -/
def H2 : Prop :=
  ∃ μ : Measure unitSphere3, IsFiniteMeasure μ ∧
    (∀ f : R4 → ℝ, ContDiff ℝ ⊤ f → (∃ x ∈ unitSphere3, f x ≠ 0) →
      0 < ∫ x : unitSphere3, (f x.1)^2 ∂μ) ∧
    (∀ ω : Form2, IsSmoothForm2 ω → ∫ x : unitSphere3, d2 ω x.1 ∂μ = 0) ∧
    (∀ f : R4 → ℝ, ContDiff ℝ ⊤ f →
      (∫ x : unitSphere3, f x.1 * (-d2 (d0 f) x.1) ∂μ) =
      ∫ x : unitSphere3, ∑ i : Fin 3, (d0 f i x.1)^2 ∂μ) ∧
    (∀ f : R4 → ℝ, ContDiff ℝ ⊤ f → (∫ x : unitSphere3, f x.1 ∂μ) = 0 →
      3 * (∫ x : unitSphere3, (f x.1)^2 ∂μ) ≤
      ∫ x : unitSphere3, ∑ i : Fin 3, (d0 f i x.1)^2 ∂μ)

/-- Curl integration by parts and the sharp curl energy inequality on divergence-free fields.
This sector can use its own integration measure; no identification with the scalar one is needed. -/
def H3 : Prop :=
  ∃ μ : Measure unitSphere3, IsFiniteMeasure μ ∧
    (∀ ω : Form2, IsSmoothForm2 ω → NonzeroOnS3 ω →
      0 < ∫ x : unitSphere3, ∑ i : Fin 3, (ω i x.1)^2 ∂μ) ∧
    (∀ ω : Form2, IsSmoothForm2 ω →
      (∫ x : unitSphere3, ∑ i : Fin 3, ω i x.1 * d1 (d1 ω) i x.1 ∂μ) =
      ∫ x : unitSphere3, ∑ i : Fin 3, (d1 ω i x.1)^2 ∂μ) ∧
    (∀ ω : Form2, IsSmoothForm2 ω → IsClosed2 ω →
      4 * (∫ x : unitSphere3, ∑ i : Fin 3, (ω i x.1)^2 ∂μ) ≤
      ∫ x : unitSphere3, ∑ i : Fin 3, (d1 ω i x.1)^2 ∂μ)

section

private lemma frame_linear (a : Fin 3) : ∃ L : R4 →L[ℝ] R4, ∀ x, L x = frameVec a x := by
  let L : R4 →ₗ[ℝ] R4 :=
    { toFun := frameVec a
      map_add' := by
        intro x y
        ext j
        fin_cases a <;> fin_cases j <;> simp [frameVec, Pi.add_apply, add_comm]
      map_smul' := by
        intro c x
        ext j
        fin_cases a <;> fin_cases j <;> simp [frameVec, Pi.smul_apply, mul_neg] }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

private lemma frame_self (a : Fin 3) (x : R4) : frameVec a (frameVec a x) = -x := by
  ext j
  fin_cases a <;> fin_cases j <;> simp [frameVec]

private lemma frame_01 (x : R4) : frameVec 1 (frameVec 0 x) = frameVec 2 x := by
  ext j
  fin_cases j <;> simp [frameVec]

private lemma frame_10 (x : R4) : frameVec 0 (frameVec 1 x) = -frameVec 2 x := by
  ext j
  fin_cases j <;> simp [frameVec]

private lemma frame_12 (x : R4) : frameVec 2 (frameVec 1 x) = frameVec 0 x := by
  ext j
  fin_cases j <;> simp [frameVec]

private lemma frame_21 (x : R4) : frameVec 1 (frameVec 2 x) = -frameVec 0 x := by
  ext j
  fin_cases j <;> simp [frameVec]

private lemma frame_20 (x : R4) : frameVec 0 (frameVec 2 x) = frameVec 1 x := by
  ext j
  fin_cases j <;> simp [frameVec]

private lemma frame_02 (x : R4) : frameVec 2 (frameVec 0 x) = -frameVec 1 x := by
  ext j
  fin_cases j <;> simp [frameVec]

private lemma sphere_basis (j : Fin 4) : Pi.single j (1 : ℝ) ∈ unitSphere3 := by
  fin_cases j <;> norm_num [unitSphere3, Set.mem_ofPred_eq, Pi.single_apply, Fin.ext_iff]

private lemma onSphere_frame (i : Fin 3) {x : R4} (hx : x ∈ unitSphere3) :
    frameVec i x ∈ unitSphere3 := by
  change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 at hx
  fin_cases i <;> simp only [unitSphere3, Set.mem_ofPred_eq, frameVec] <;> linarith only [hx]

private lemma frame_const (i : Fin 3) (c : ℝ) (x : R4) :
    frameDeriv i (fun _ => c) x = 0 := by simp [frameDeriv]

private lemma d1_const (c : Fin 3 → ℝ) :
    d1 (fun i _ => c i) = fun i _ => -2 * c i := by
  funext i x
  fin_cases i <;> simp [d1, frame_const]

private lemma d2_const (c : Fin 3 → ℝ) : d2 (fun i _ => c i) = fun _ => 0 := by
  funext x
  simp [d2, frame_const]

private lemma frame_linear_scalar (l : R4 →L[ℝ] ℝ) (i : Fin 3) (x : R4) :
    frameDeriv i l x = l (frameVec i x) := by simp [frameDeriv]

private lemma frame_twice_linear (l : R4 →L[ℝ] ℝ) (i j : Fin 3) (x : R4) :
    frameDeriv i (frameDeriv j l) x = l (frameVec j (frameVec i x)) := by
  obtain ⟨L, hL⟩ := frame_linear j
  have h : frameDeriv j l = (l.comp L : R4 → ℝ) := by
    funext y
    simp [frame_linear_scalar, hL]
  rw [h, frame_linear_scalar]
  simp [hL]

private lemma d1_d0_linear (l : R4 →L[ℝ] ℝ) : d1 (d0 l) = fun _ _ => 0 := by
  funext i x
  fin_cases i
  · change frameDeriv 1 (frameDeriv 2 l) x - frameDeriv 2 (frameDeriv 1 l) x - 2 * frameDeriv 0 l x = 0
    rw [frame_twice_linear, frame_twice_linear, frame_12, frame_21, map_neg, frame_linear_scalar]
    ring
  · change frameDeriv 2 (frameDeriv 0 l) x - frameDeriv 0 (frameDeriv 2 l) x - 2 * frameDeriv 1 l x = 0
    rw [frame_twice_linear, frame_twice_linear, frame_20, frame_02, map_neg, frame_linear_scalar]
    ring
  · change frameDeriv 0 (frameDeriv 1 l) x - frameDeriv 1 (frameDeriv 0 l) x - 2 * frameDeriv 2 l x = 0
    rw [frame_twice_linear, frame_twice_linear, frame_01, frame_10, map_neg, frame_linear_scalar]
    ring

private lemma d2_d0_linear (l : R4 →L[ℝ] ℝ) : d2 (d0 l) = fun x => -3 * l x := by
  funext x
  change frameDeriv 0 (frameDeriv 0 l) x + frameDeriv 1 (frameDeriv 1 l) x +
    frameDeriv 2 (frameDeriv 2 l) x = -3 * l x
  rw [frame_twice_linear, frame_twice_linear, frame_twice_linear]
  simp only [frame_self, map_neg]
  ring

private lemma linear_nonzero_gradient (l : R4 →L[ℝ] ℝ) (hl : l ≠ 0) :
    NonzeroOnS3 (d0 l) := by
  by_contra hn
  have hz (j : Fin 4) : l (Pi.single j 1) = 0 := by
    let x : R4 := Pi.single j 1
    have h : d0 l 0 (frameVec 0 x) = 0 := by
      by_contra h'
      exact hn ⟨frameVec 0 x, onSphere_frame 0 (sphere_basis j), 0, h'⟩
    simpa [d0, frame_linear_scalar, frame_self, x] using h
  apply hl
  ext x
  have hx : (∑ j : Fin 4, x j • Pi.single j (1 : ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  rw [← hx, map_sum]
  simp [hz]

lemma explicit_families : H1 := by
  constructor
  · intro c hc
    have hn : ∃ i, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    obtain ⟨i, hi⟩ := hn
    refine ⟨fun _ => contDiff_const, ⟨Pi.single 0 1, sphere_basis 0, i, hi⟩, ?_, ?_⟩
    · intro x _
      rw [d2_const]
    · intro x _ j
      simp [hodgeLaplacian2, codiff3, codiff2, d2_const, d1_const, d0, frame_const]
      ring
  · intro l hl
    refine ⟨?_, linear_nonzero_gradient l hl, ?_⟩
    · intro i
      obtain ⟨L, hL⟩ := frame_linear i
      have he : d0 l i = (l.comp L : R4 → ℝ) := by
        funext x
        simp [d0, frame_linear_scalar, hL]
      rw [he]
      exact (l.comp L).contDiff
    · intro x _ i
      have h : (fun y => -3 * l y) = ((-3 : ℝ) • l : R4 →L[ℝ] ℝ) := rfl
      unfold hodgeLaplacian2 codiff3 codiff2
      rw [d2_d0_linear, h, d1_d0_linear]
      change -frameDeriv i (⇑((-3 : ℝ) • l)) x + d1 (fun j _ => (0 : Fin 3 → ℝ) j) i x =
        3 * frameDeriv i l x
      rw [frame_linear_scalar, frame_linear_scalar, d1_const]
      simp

private lemma smooth_frame (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (frameDeriv a f) := by
  obtain ⟨L, hL⟩ := frame_linear a
  have h : frameDeriv a f = fun x => fderiv ℝ f x (L x) := by
    funext x
    rw [frameDeriv, hL]
  rw [h]
  exact (hf.fderiv_right (by simp)).clm_apply L.contDiff

private lemma smooth_div {ω : Form2} (hω : IsSmoothForm2 ω) : ContDiff ℝ ⊤ (d2 ω) :=
  ((smooth_frame 0 (hω 0)).add (smooth_frame 1 (hω 1))).add (smooth_frame 2 (hω 2))

private lemma smooth_curl {ω : Form2} (hω : IsSmoothForm2 ω) : IsSmoothForm2 (d1 ω) := by
  intro i
  fin_cases i
  · exact ((smooth_frame 1 (hω 2)).sub (smooth_frame 2 (hω 1))).sub (ContDiff.const_smul (2 : ℝ) (hω 0))
  · exact ((smooth_frame 2 (hω 0)).sub (smooth_frame 0 (hω 2))).sub (ContDiff.const_smul (2 : ℝ) (hω 1))
  · exact ((smooth_frame 0 (hω 1)).sub (smooth_frame 1 (hω 0))).sub (ContDiff.const_smul (2 : ℝ) (hω 2))

private lemma frame_sub (a : Fin 3) {f g : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (x : R4) :
    frameDeriv a (fun y => f y - g y) x = frameDeriv a f x - frameDeriv a g x := by
  simp only [frameDeriv, fderiv_fun_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), sub_apply]

private lemma frame_mul (a : Fin 3) (c : ℝ) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv a (fun y => c * f y) x = c * frameDeriv a f x := by
  simp [frameDeriv, fderiv_const_mul (hf.differentiable (by simp) x)]

private lemma frame_second (a b : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    frameDeriv a (frameDeriv b f) x = fderiv ℝ f x (frameVec b (frameVec a x)) +
      fderiv ℝ (fderiv ℝ f) x (frameVec a x) (frameVec b x) := by
  obtain ⟨L, hL⟩ := frame_linear b
  have hd : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ⊤) (by simp)).differentiable (by simp)
  have he : frameDeriv b f = fun y => fderiv ℝ f y (L y) := by
    funext y
    rw [frameDeriv, hL]
  rw [he, frameDeriv, ((hd x).hasFDerivAt.clm_apply L.hasFDerivAt).fderiv]
  simp [hL]

private lemma frame_comm (a b c : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4)
    (hab : frameVec b (frameVec a x) = frameVec c x)
    (hba : frameVec a (frameVec b x) = -frameVec c x) :
    frameDeriv a (frameDeriv b f) x - frameDeriv b (frameDeriv a f) x = 2 * frameDeriv c f x := by
  have hd : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ⊤) (by simp)).differentiable (by simp)
  have hs := second_derivative_symmetric
    (fun y => (hf.differentiable (by simp) y).hasFDerivAt) (hd x).hasFDerivAt (frameVec a x) (frameVec b x)
  rw [frame_second a b hf, frame_second b a hf, hab, hba, map_neg, hs, frameDeriv]
  ring

private lemma frame_curl_expr {ω : Form2} (hω : IsSmoothForm2 ω) (a b c : Fin 3) (x : R4) :
    frameDeriv a (fun y => frameDeriv b (ω c) y - frameDeriv c (ω b) y - 2 * ω a y) x =
      frameDeriv a (frameDeriv b (ω c)) x - frameDeriv a (frameDeriv c (ω b)) x -
      2 * frameDeriv a (ω a) x := by
  have hb := smooth_frame b (hω c)
  have hc := smooth_frame c (hω b)
  have ha : ContDiff ℝ ⊤ (fun y => 2 * ω a y) := contDiff_const.mul (hω a)
  rw [frame_sub a (hb.sub hc) ha, frame_sub a hb hc, frame_mul a 2 (hω a)]

private lemma div_curl {ω : Form2} (hω : IsSmoothForm2 ω) (x : R4) : d2 (d1 ω) x = 0 := by
  have h0 := frame_curl_expr hω 0 1 2 x
  have h1 := frame_curl_expr hω 1 2 0 x
  have h2 := frame_curl_expr hω 2 0 1 x
  change frameDeriv 0 (d1 ω 0) x = _ at h0
  change frameDeriv 1 (d1 ω 1) x = _ at h1
  change frameDeriv 2 (d1 ω 2) x = _ at h2
  rw [d2, h0, h1, h2]
  linarith only [frame_comm 0 1 2 (hω 2) x (frame_01 x) (frame_10 x),
    frame_comm 1 2 0 (hω 0) x (frame_12 x) (frame_21 x),
    frame_comm 2 0 1 (hω 1) x (frame_20 x) (frame_02 x)]

-- Tangential derivatives only depend on the restriction, even for off-sphere extensions.
private lemma frame_congr (a : Fin 3) {f g : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (h : Set.EqOn f g unitSphere3) {x : R4} (hx : x ∈ unitSphere3) :
    frameDeriv a f x = frameDeriv a g x := by
  let γ (t : ℝ) : R4 := Real.cos t • x + Real.sin t • frameVec a x
  have hγ0 : γ 0 = x := by simp [γ]
  have hs (t : ℝ) : γ t ∈ unitSphere3 := by
    change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 at hx
    fin_cases a <;> simp only [γ, unitSphere3, Set.mem_ofPred_eq, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, frameVec] <;>
      calc
        _ = (Real.cos t ^ 2 + Real.sin t ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq, hx, mul_one]
  have hγ : HasDerivAt γ (frameVec a x) 0 := by
    change HasDerivAt ((fun t => Real.cos t • x) + (fun t => Real.sin t • frameVec a x)) _ _
    simpa only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] using
      (((Real.hasDerivAt_cos 0).smul_const x).add ((Real.hasDerivAt_sin 0).smul_const (frameVec a x)))
  have hcf : HasDerivAt (f ∘ γ) (frameDeriv a f x) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (hf.differentiable (by simp) x).hasFDerivAt hγ hγ0.symm
  have hcg : HasDerivAt (g ∘ γ) (frameDeriv a g x) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (hg.differentiable (by simp) x).hasFDerivAt hγ hγ0.symm
  have he : f ∘ γ = g ∘ γ := funext fun t => h (hs t)
  rw [he] at hcf
  exact hcf.unique hcg

private lemma smooth_lap {ω : Form2} (hω : IsSmoothForm2 ω) :
    IsSmoothForm2 (hodgeLaplacian2 ω) := by
  intro i
  exact (smooth_frame i (smooth_div hω)).neg.add (smooth_curl (smooth_curl hω) i)

private lemma div_lap {ω : Form2} (hω : IsSmoothForm2 ω) (x : R4) :
    d2 (hodgeLaplacian2 ω) x = -d2 (d0 (d2 ω)) x := by
  have he : hodgeLaplacian2 ω = fun i y => d1 (d1 ω) i y - d0 (d2 ω) i y := by
    funext i y
    simp [hodgeLaplacian2, codiff3, codiff2, sub_eq_add_neg, add_comm]
  have hc := smooth_curl (smooth_curl hω)
  have hg (i) : ContDiff ℝ ⊤ (d0 (d2 ω) i) := smooth_frame i (smooth_div hω)
  rw [he, d2, frame_sub 0 (hc 0) (hg 0), frame_sub 1 (hc 1) (hg 1), frame_sub 2 (hc 2) (hg 2)]
  have hz := div_curl (smooth_curl hω) x
  unfold d2 at hz ⊢
  linarith only [hz]

private lemma scalar_eigen {ω : Form2} {lam : ℝ} (hω : IsSmoothForm2 ω)
    (he : ∀ x ∈ unitSphere3, ∀ i, hodgeLaplacian2 ω i x = lam * ω i x)
    {x : R4} (hx : x ∈ unitSphere3) : -d2 (d0 (d2 ω)) x = lam * d2 ω x := by
  have hd (i) : frameDeriv i (hodgeLaplacian2 ω i) x = lam * frameDeriv i (ω i) x := by
    rw [← frame_mul i lam (hω i) x]
    exact frame_congr i (smooth_lap hω i) (ContDiff.const_smul lam (hω i)) (fun y hy => he y hy i) hx
  rw [← div_lap hω x, d2, d2, hd 0, hd 1, hd 2]
  ring

private lemma closed_curl_eigen {ω : Form2} {lam : ℝ} (hω : IsSmoothForm2 ω)
    (hc : IsClosed2 ω) (he : ∀ x ∈ unitSphere3, ∀ i, hodgeLaplacian2 ω i x = lam * ω i x)
    {x : R4} (hx : x ∈ unitSphere3) (i : Fin 3) : d1 (d1 ω) i x = lam * ω i x := by
  have hz := frame_congr i (smooth_div hω) (contDiff_const (c := (0 : ℝ))) hc hx
  rw [frame_const] at hz
  simpa [hodgeLaplacian2, codiff3, codiff2, d0, hz] using he x hx i

private lemma closed_bound (h3 : H3) {ω : Form2} {lam : ℝ} (hω : IsSmoothForm2 ω)
    (hn : NonzeroOnS3 ω) (hc : IsClosed2 ω)
    (he : ∀ x ∈ unitSphere3, ∀ i, hodgeLaplacian2 ω i x = lam * ω i x) : 4 ≤ lam := by
  obtain ⟨μ, _, hpos, hibp, hgap⟩ := h3
  have hE : (∫ x : unitSphere3, ∑ i : Fin 3, ω i x.1 * d1 (d1 ω) i x.1 ∂μ) =
      lam * (∫ x : unitSphere3, ∑ i : Fin 3, (ω i x.1)^2 ∂μ) := by
    rw [← integral_const_mul]
    apply congrArg (fun f : unitSphere3 → ℝ => ∫ x, f x ∂μ)
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [closed_curl_eigen hω hc he x.2 i]
    ring
  have h := hgap ω hω hc
  rw [← hibp ω hω, hE] at h
  exact le_of_mul_le_mul_right h (hpos ω hω hn)

private lemma nonclosed_bound (h2 : H2) {ω : Form2} {lam : ℝ} (hω : IsSmoothForm2 ω)
    (hn : ∃ x ∈ unitSphere3, d2 ω x ≠ 0)
    (he : ∀ x ∈ unitSphere3, ∀ i, hodgeLaplacian2 ω i x = lam * ω i x) : 3 ≤ lam := by
  obtain ⟨μ, _, hpos, hmean, hibp, hgap⟩ := h2
  have hs := smooth_div hω
  have hE : (∫ x : unitSphere3, d2 ω x.1 * (-d2 (d0 (d2 ω)) x.1) ∂μ) =
      lam * (∫ x : unitSphere3, (d2 ω x.1)^2 ∂μ) := by
    rw [← integral_const_mul]
    apply congrArg (fun f : unitSphere3 → ℝ => ∫ x, f x ∂μ)
    funext x
    rw [scalar_eigen hω he x.2]
    ring
  have h := hgap (d2 ω) hs (hmean ω hω)
  rw [← hibp (d2 ω) hs, hE] at h
  exact le_of_mul_le_mul_right h (hpos (d2 ω) hs hn)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_452089.main := by
  intro h1 h2 h3
  obtain ⟨hconst, hlin⟩ := h1
  let l : R4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hl : l ≠ 0 := by
    intro h
    have hz := DFunLike.congr_fun h (Pi.single 0 1 : R4)
    norm_num [l, Pi.single_apply] at hz
  let c : Fin 3 → ℝ := fun _ => 1
  have hc : c ≠ 0 := by
    intro h
    have hz := congrFun h 0
    norm_num [c] at hz
  refine ⟨⟨⟨d0 l, hlin l hl⟩, ?_⟩, ⟨⟨(fun i _ => c i), hconst c hc⟩, ?_⟩⟩
  · rintro lam ⟨ω, hw, hn, he⟩
    by_cases hcl : IsClosed2 ω
    · exact le_trans (by norm_num) (closed_bound h3 hw hn hcl he)
    · apply nonclosed_bound h2 hw _ he
      unfold IsClosed2 at hcl
      push Not at hcl
      exact hcl
  · rintro lam ⟨ω, hw, hn, hcl, he⟩
    exact closed_bound h3 hw hn hcl he

end

end OMA.R_mo_452089_R1
