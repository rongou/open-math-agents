import OMAStatements.S_mo_277389
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Topology
open scoped BigOperators Real

namespace OMA.P_mo_277389

open OMA.S_mo_277389

/-- The punctured Euclidean space `ℝⁿ \ {0}`. -/
private def puncturedSpace (n : ℕ) : Set (Fin n → ℝ) := {x | x ≠ 0}

/-- A smooth Riemannian metric on `ℝⁿ \ {0}`. -/
private abbrev IsSmoothRiemannianMetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSmoothRiemannianMetricOn (puncturedSpace n) g

/-! ### Section 1: Concrete `3 × 3` nonsingular matrix `A0` and its explicit trajectories -/

/-- The nonsingular `3 × 3` matrix `diag(R_{π/2}, 1)` with determinant `1`. -/
private def A0 : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

private lemma A0_det : A0.det = 1 := by
  simp [A0, Matrix.det_fin_three]

private lemma A0_det_ne_zero : A0.det ≠ 0 := by
  rw [A0_det]; norm_num

private lemma A0_mulVec_0 (x : Fin 3 → ℝ) : (A0.mulVec x) 0 = -x 1 := by
  simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma A0_mulVec_1 (x : Fin 3 → ℝ) : (A0.mulVec x) 1 = x 0 := by
  simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma A0_mulVec_2 (x : Fin 3 → ℝ) : (A0.mulVec x) 2 = x 2 := by
  simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma A0_mulVec_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : A0.mulVec x ≠ 0 := by
  intro h0
  apply hx
  ext i
  match i with
  | 0 =>
    have h1 : (A0.mulVec x) 1 = 0 := congrFun h0 1
    rw [A0_mulVec_1] at h1; exact h1
  | 1 =>
    have h0' : (A0.mulVec x) 0 = 0 := congrFun h0 0
    rw [A0_mulVec_0] at h0'; simp; linarith
  | 2 =>
    have h2 : (A0.mulVec x) 2 = 0 := congrFun h0 2
    rw [A0_mulVec_2] at h2; exact h2

/-- Explicit closed-form trajectory of `γ'(t) = A0 *ᵥ γ(t)` with `γ(0) = x₀`. -/
private noncomputable def traj (x₀ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![x₀ 0 * Real.cos t - x₀ 1 * Real.sin t,
    x₀ 0 * Real.sin t + x₀ 1 * Real.cos t,
    x₀ 2 * Real.exp t]

private lemma traj_zero (x₀ : Fin 3 → ℝ) : traj x₀ 0 = x₀ := by
  ext i; fin_cases i <;> simp [traj]

private lemma traj_ne_zero {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ≠ 0) (t : ℝ) : traj x₀ t ≠ 0 := by
  intro h0
  have h00 : traj x₀ t 0 = 0 := congrFun h0 0
  have h01 : traj x₀ t 1 = 0 := congrFun h0 1
  have h02 : traj x₀ t 2 = 0 := congrFun h0 2
  simp only [traj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h00 h01 h02
  have hsq : x₀ 0 ^ 2 + x₀ 1 ^ 2 = 0 := by
    have hcs := Real.cos_sq_add_sin_sq t
    have h1 : (x₀ 0 * Real.cos t - x₀ 1 * Real.sin t) ^ 2 +
        (x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) ^ 2 =
        (x₀ 0 ^ 2 + x₀ 1 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    rw [h00, h01, hcs, mul_one] at h1
    linarith
  have hx0 : x₀ 0 = 0 := by nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1)]
  have hx1 : x₀ 1 = 0 := by nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1)]
  have hx2 : x₀ 2 = 0 := (mul_eq_zero.mp h02).resolve_right (Real.exp_pos t).ne'
  apply hx₀
  ext i; fin_cases i <;> dsimp only <;> assumption

private lemma hasDerivAt_traj (x₀ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (traj x₀) (A0.mulVec (traj x₀ t)) t := by
  rw [hasDerivAt_pi]
  intro i
  match i with
  | 0 =>
    rw [A0_mulVec_0]
    simp only [traj, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : HasDerivAt (fun u => x₀ 0 * Real.cos u - x₀ 1 * Real.sin u)
        (x₀ 0 * -Real.sin t - x₀ 1 * Real.cos t) t :=
      ((Real.hasDerivAt_cos t).const_mul (x₀ 0)).sub ((Real.hasDerivAt_sin t).const_mul (x₀ 1))
    rw [show x₀ 0 * -Real.sin t - x₀ 1 * Real.cos t =
      -(x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) by ring] at h1
    exact h1
  | 1 =>
    rw [A0_mulVec_1]
    simp only [traj, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : HasDerivAt (fun u => x₀ 0 * Real.sin u + x₀ 1 * Real.cos u)
        (x₀ 0 * Real.cos t + x₀ 1 * -Real.sin t) t :=
      ((Real.hasDerivAt_sin t).const_mul (x₀ 0)).add ((Real.hasDerivAt_cos t).const_mul (x₀ 1))
    rw [show x₀ 0 * Real.cos t + x₀ 1 * -Real.sin t =
      x₀ 0 * Real.cos t - x₀ 1 * Real.sin t by ring] at h1
    exact h1
  | 2 =>
    rw [A0_mulVec_2]
    simp only [traj, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact (Real.hasDerivAt_exp t).const_mul (x₀ 2)

/-! ### Section 2: Calculus helpers on `Fin 3 → ℝ` -/

private lemma vec_eq_sum_single (v : Fin 3 → ℝ) :
    v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_apply_eq_sum {f : (Fin 3 → ℝ) → ℝ} (x v : Fin 3 → ℝ) :
    fderiv ℝ f x v = ∑ i : Fin 3, partialDeriv i f x * v i := by
  conv_lhs => rw [vec_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, partialDeriv, mul_comm]

private lemma hasDerivAt_comp_vec {f : (Fin 3 → ℝ) → ℝ} {c : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (c s)) (hc : HasDerivAt c v s) :
    HasDerivAt (fun u => f (c u)) (∑ i : Fin 3, partialDeriv i f (c s) * v i) s := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hc
  rwa [fderiv_apply_eq_sum] at hcomp

private lemma hasDerivAt_line_single (x : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => x + t • Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) (0 : ℝ) := by
  let e : Fin 3 → ℝ := Pi.single k (1 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => t • e) ((1 : ℝ) • e) (0 : ℝ) :=
    (hasDerivAt_id' (0 : ℝ)).smul_const e
  simpa [e] using h1.const_add x

private lemma hasDerivAt_along_single {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single k (1 : ℝ))) (partialDeriv k f x) (0 : ℝ) := by
  have hx0 : x + (0 : ℝ) • Pi.single k (1 : ℝ) = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
    rw [hx0]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_single x k)

private lemma partialDeriv_eq_deriv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv k f x = deriv (fun t : ℝ => f (x + t • Pi.single k (1 : ℝ))) 0 :=
  (hasDerivAt_along_single k hf).deriv.symm

private lemma partialDeriv_mul {f h : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    partialDeriv k (fun y => f y * h y) x =
      partialDeriv k f x * h x + f x * partialDeriv k h x := by
  have h1 := hasDerivAt_along_single k hf
  have h2 := hasDerivAt_along_single k hh
  have hm : HasDerivAt (fun t : ℝ => f (x + t • Pi.single k (1 : ℝ)) * h (x + t • Pi.single k (1 : ℝ)))
      (partialDeriv k f x * h (x + (0 : ℝ) • Pi.single k (1 : ℝ)) +
        f (x + (0 : ℝ) • Pi.single k (1 : ℝ)) * partialDeriv k h x) 0 := h1.mul h2
  have hmul_diff : DifferentiableAt ℝ (fun y => f y * h y) x := hf.fun_mul hh
  rw [partialDeriv_eq_deriv k hmul_diff, hm.deriv]
  simp

private lemma partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (k : Fin 3) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv k (f i) x := by
  have hsum := HasDerivAt.fun_sum (u := s) fun i hi => hasDerivAt_along_single k (hf i hi)
  have hdiff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
    DifferentiableAt.fun_sum hf
  rw [partialDeriv_eq_deriv k hdiff]
  exact hsum.deriv

private lemma uIcc_subset_Ioo_of_mem {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b := by
  intro u hu
  rw [mem_uIcc] at hu
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hy.2⟩
  · exact ⟨lt_of_lt_of_le hy.1 h1, lt_of_le_of_lt h2 hx.2⟩

private lemma uIcc_subset_Ioi_of_mem {a x y : ℝ} (hx : x ∈ Ioi a) (hy : y ∈ Ioi a) :
    uIcc x y ⊆ Ioi a := by
  intro u hu
  rw [mem_uIcc] at hu
  rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact lt_of_lt_of_le hx h1
  · exact lt_of_lt_of_le hy h1

private lemma is_const_on_Ioo_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    f y = f x := by
  have hsub : uIcc x y ⊆ Ioo a b := uIcc_subset_Ioo_of_mem hx hy
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc x y)
    (fun u hu => (hf u (hsub hu)).differentiableAt)
    (fun u hu => by rw [(hf u (hsub hu)).deriv, norm_zero])
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

private lemma is_const_on_Ioi_of_hasDerivAt_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ∈ Ioi a, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ Ioi a) (hy : y ∈ Ioi a) :
    f y = f x := by
  have hsub : uIcc x y ⊆ Ioi a := uIcc_subset_Ioi_of_mem hx hy
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc x y)
    (fun u hu => (hf u (hsub hu)).differentiableAt)
    (fun u hu => by rw [(hf u (hsub hu)).deriv, norm_zero])
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

private lemma contDiffAt_deriv_one_of_two {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    ContDiffAt ℝ 1 (deriv f) s := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (by norm_num)
  have hcomp : ContDiffAt ℝ 1 (fun u => fderiv ℝ f u (1 : ℝ)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s h1
  exact hcomp

/-! ### Section 3: Adapted 1-form `ω` and its fundamental PDE identity -/

section MetricData

variable (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)

/-- Squared `g`-norm of the linear vector field `X(x) = A0 *ᵥ x`. -/
private noncomputable def quadForm (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, g x i j * (A0.mulVec x) i * (A0.mulVec x) j

/-- `g`-norm of `X(x) = A0 *ᵥ x`. -/
private noncomputable def lam (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (quadForm g x)

/-- Unit vector field `U(x) = X(x) / ‖X(x)‖_g`. -/
private noncomputable def Uvec (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (lam g x)⁻¹ * (A0.mulVec x) i

/-- Metric dual 1-form `ω_k(x) = ∑_j g_{kj}(x) U_j(x)`. -/
private noncomputable def omega (x : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ∑ j : Fin 3, g x k j * Uvec g x j

private lemma isOpen_punctured3 : IsOpen (puncturedSpace 3) := isOpen_ne

private lemma g_contDiffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (i j : Fin 3) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => g y i j) x :=
  (hg.1 i j).contDiffAt (isOpen_punctured3.mem_nhds hx)

private lemma g_diffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (i j : Fin 3) : DifferentiableAt ℝ (fun y => g y i j) x :=
  (g_contDiffAt g hg hx i j).differentiableAt (by simp)

private lemma A0_mulVec_contDiff (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => (A0.mulVec x) i) := by
  fin_cases i <;> dsimp only
  · simpa [A0_mulVec_0] using (contDiff_apply ℝ ℝ (1 : Fin 3)).neg
  · simpa [A0_mulVec_1] using contDiff_apply ℝ ℝ (0 : Fin 3)
  · simpa [A0_mulVec_2] using contDiff_apply ℝ ℝ (2 : Fin 3)

private lemma quadForm_pos (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < quadForm g x :=
  hg.2.2 x hx (A0.mulVec x) (A0_mulVec_ne_zero hx)

private lemma lam_pos (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < lam g x :=
  Real.sqrt_pos.mpr (quadForm_pos g hg hx)

private lemma quadForm_contDiffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (quadForm g) x := by
  unfold quadForm
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact ((g_contDiffAt g hg hx i j).mul (A0_mulVec_contDiff i).contDiffAt).mul
    (A0_mulVec_contDiff j).contDiffAt

private lemma lam_contDiffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (lam g) x :=
  ContDiffAt.sqrt (quadForm_contDiffAt g hg hx) (quadForm_pos g hg hx).ne'

private lemma Uvec_contDiffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (i : Fin 3) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Uvec g y i) x :=
  ((lam_contDiffAt g hg hx).inv (lam_pos g hg hx).ne').mul (A0_mulVec_contDiff i).contDiffAt

private lemma Uvec_diffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (i : Fin 3) : DifferentiableAt ℝ (fun y => Uvec g y i) x :=
  (Uvec_contDiffAt g hg hx i).differentiableAt (by simp)

private lemma omega_contDiffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (k : Fin 3) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => omega g y k) x := by
  unfold omega
  exact ContDiffAt.sum fun j _ => (g_contDiffAt g hg hx k j).mul (Uvec_contDiffAt g hg hx j)

private lemma omega_diffAt (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (k : Fin 3) : DifferentiableAt ℝ (fun y => omega g y k) x :=
  (omega_contDiffAt g hg hx k).differentiableAt (by simp)

private lemma omega_contDiffOn (hg : IsSmoothRiemannianMetric g) (k : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => omega g y k) (puncturedSpace 3) :=
  fun _ hx => (omega_contDiffAt g hg hx k).contDiffWithinAt

private lemma partialDeriv_omega_continuousOn (hg : IsSmoothRiemannianMetric g) (j k : Fin 3) :
    ContinuousOn (fun y => partialDeriv j (fun z => omega g z k) y) (puncturedSpace 3) := by
  intro x hx
  have hf : ContinuousAt (fderiv ℝ (fun z => omega g z k)) x :=
    ((omega_contDiffAt g hg hx k).fderiv_right (m := (0 : ℕ)) (by simp)).continuousAt
  let ej : Fin 3 → ℝ := Pi.single j (1 : ℝ)
  have hEval : Continuous (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L ej) :=
    (ContinuousLinearMap.apply ℝ ℝ ej : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous
  exact (hEval.continuousAt.comp hf).continuousWithinAt

private lemma g_Uvec_sq_eq_one (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, g x i j * Uvec g x i * Uvec g x j = 1 := by
  have hlam_sq : (lam g x) ^ 2 = quadForm g x := Real.sq_sqrt (quadForm_pos g hg hx).le
  have hfactor : ∑ i : Fin 3, ∑ j : Fin 3, g x i j * Uvec g x i * Uvec g x j =
      ((lam g x) ^ 2)⁻¹ * quadForm g x := by
    unfold Uvec quadForm
    simp only [Fin.sum_univ_three]
    ring
  rw [hfactor, hlam_sq, inv_mul_cancel₀ (quadForm_pos g hg hx).ne']

private lemma omega_dot_Uvec_eq_one (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∑ j : Fin 3, omega g x j * Uvec g x j = 1 := by
  have h1 := g_Uvec_sq_eq_one g hg hx
  rw [← h1]
  unfold omega
  simp only [Fin.sum_univ_three]
  ring

private lemma omega_dot_A0_eq_lam (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∑ j : Fin 3, omega g x j * (A0.mulVec x) j = lam g x := by
  have h1 := omega_dot_Uvec_eq_one g hg hx
  have hlam_ne : lam g x ≠ 0 := (lam_pos g hg hx).ne'
  have h2 : ∑ j : Fin 3, omega g x j * (A0.mulVec x) j =
      lam g x * ∑ j : Fin 3, omega g x j * Uvec g x j := by
    unfold Uvec
    simp only [Fin.sum_univ_three]
    field_simp [hlam_ne]
  rw [h2, h1, mul_one]

/-- Differentiating `∑_{i,j} g_{ij} U_i U_j = 1` and `∑_j ω_j U_j = 1` in direction `e_k` yields
`∑_j (∂_k ω_j) U_j = (1/2) ∑_{i,j} (∂_k g_{ij}) U_i U_j`. -/
private lemma partialDeriv_omega_dot_Uvec (hg : IsSmoothRiemannianMetric g) {x : Fin 3 → ℝ}
    (hx : x ≠ 0) (k : Fin 3) :
    ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x * Uvec g x j =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv k (fun y => g y i j) x * Uvec g x i * Uvec g x j := by
  have hsymm := hg.2.1 x hx
  have hconst1 : (fun y => ∑ i : Fin 3, ∑ j : Fin 3, g y i j * Uvec g y i * Uvec g y j) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (isOpen_punctured3.mem_nhds hx) fun y hy => g_Uvec_sq_eq_one g hg hy
  have hd1_zero : partialDeriv k
      (fun y => ∑ i : Fin 3, ∑ j : Fin 3, g y i j * Uvec g y i * Uvec g y j) x = 0 := by
    unfold partialDeriv
    rw [hconst1.fderiv_eq, show (fun _ : Fin 3 → ℝ => (1 : ℝ)) = Function.const _ (1 : ℝ) from rfl,
      fderiv_const]
    simp
  have hd1_exp : partialDeriv k
      (fun y => ∑ i : Fin 3, ∑ j : Fin 3, g y i j * Uvec g y i * Uvec g y j) x =
      (∑ i : Fin 3, ∑ j : Fin 3, partialDeriv k (fun y => g y i j) x * Uvec g x i * Uvec g x j) +
      2 * (∑ i : Fin 3, ∑ j : Fin 3, g x i j * Uvec g x i * partialDeriv k (fun y => Uvec g y j) x) := by
    have hdiff_i : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun y => ∑ j : Fin 3, g y i j * Uvec g y i * Uvec g y j) x :=
      fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((g_diffAt g hg hx i j).fun_mul (Uvec_diffAt g hg hx i)).fun_mul (Uvec_diffAt g hg hx j)
    rw [partialDeriv_finset_sum Finset.univ k hdiff_i]
    have hinner : ∀ i : Fin 3,
        partialDeriv k (fun y => ∑ j : Fin 3, g y i j * Uvec g y i * Uvec g y j) x =
        ∑ j : Fin 3, (partialDeriv k (fun y => g y i j) x * Uvec g x i * Uvec g x j +
          g x i j * partialDeriv k (fun y => Uvec g y i) x * Uvec g x j +
          g x i j * Uvec g x i * partialDeriv k (fun y => Uvec g y j) x) := by
      intro i
      rw [partialDeriv_finset_sum Finset.univ k (fun j _ =>
        ((g_diffAt g hg hx i j).fun_mul (Uvec_diffAt g hg hx i)).fun_mul (Uvec_diffAt g hg hx j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_mul k ((g_diffAt g hg hx i j).fun_mul (Uvec_diffAt g hg hx i)) (Uvec_diffAt g hg hx j),
        partialDeriv_mul k (g_diffAt g hg hx i j) (Uvec_diffAt g hg hx i)]
      ring
    simp_rw [hinner, Fin.sum_univ_three]
    have h01 := hsymm 0 1
    have h02 := hsymm 0 2
    have h12 := hsymm 1 2
    rw [h01, h02, h12]; ring
  have hconst2 : (fun y => ∑ j : Fin 3, omega g y j * Uvec g y j) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (isOpen_punctured3.mem_nhds hx) fun y hy => omega_dot_Uvec_eq_one g hg hy
  have hd2_zero : partialDeriv k (fun y => ∑ j : Fin 3, omega g y j * Uvec g y j) x = 0 := by
    unfold partialDeriv
    rw [hconst2.fderiv_eq, show (fun _ : Fin 3 → ℝ => (1 : ℝ)) = Function.const _ (1 : ℝ) from rfl,
      fderiv_const]
    simp
  have hd2_exp : partialDeriv k (fun y => ∑ j : Fin 3, omega g y j * Uvec g y j) x =
      (∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x * Uvec g x j) +
      (∑ i : Fin 3, ∑ j : Fin 3, g x i j * Uvec g x i * partialDeriv k (fun y => Uvec g y j) x) := by
    have hdiff_j : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun y => omega g y j * Uvec g y j) x :=
      fun j _ => (omega_diffAt g hg hx j).fun_mul (Uvec_diffAt g hg hx j)
    rw [partialDeriv_finset_sum Finset.univ k hdiff_j]
    have hterm : ∀ j : Fin 3,
        partialDeriv k (fun y => omega g y j * Uvec g y j) x =
        partialDeriv k (fun y => omega g y j) x * Uvec g x j +
        omega g x j * partialDeriv k (fun y => Uvec g y j) x :=
      fun j => partialDeriv_mul k (omega_diffAt g hg hx j) (Uvec_diffAt g hg hx j)
    simp_rw [hterm, omega, Fin.sum_univ_three]
    have h01 := hsymm 0 1
    have h02 := hsymm 0 2
    have h12 := hsymm 1 2
    rw [h01, h02, h12]; ring
  linarith

/-- Core geometric identity: if `g` makes every trajectory of `X' = A0 *ᵥ X` an unparametrized
geodesic, then `ι_X dω = 0` everywhere on `ℝ³ \ {0}`, i.e.
`∑_j (∂_j ω_k - ∂_k ω_j) (A0 *ᵥ x)_j = 0`. -/
private lemma interior_prod_domega_eq_zero (hg : IsSmoothRiemannianMetric g)
    (hgeod : ∀ (γ : ℝ → Fin 3 → ℝ),
      (∀ t : ℝ, γ t ∈ puncturedSpace 3) →
      (∀ t : ℝ, HasDerivAt γ (A0.mulVec (γ t)) t) →
      ∀ t₀ : ℝ, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧ ContDiffOn ℝ 2 τ (Ioo (-ε) ε) ∧ τ 0 = t₀ ∧
        (∀ s ∈ Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn (puncturedSpace 3) g (γ ∘ τ) (Ioo (-ε) ε))
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ≠ 0) (k : Fin 3) :
    ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ * (A0.mulVec x₀) j =
      ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x₀ * (A0.mulVec x₀) j := by
  obtain ⟨ε, τ, hε, hτ_cd, hτ0, hτ'_ne, hc_geod⟩ :=
    hgeod (traj x₀) (fun t => traj_ne_zero hx₀ t) (hasDerivAt_traj x₀) 0
  let I : Set ℝ := Ioo (-ε) ε
  let c : ℝ → Fin 3 → ℝ := traj x₀ ∘ τ
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε, hε⟩
  have hc0 : c 0 = x₀ := by simp [c, hτ0, traj_zero]
  have hτ_diff : ∀ s ∈ I, DifferentiableAt ℝ τ s := fun s hs =>
    (hτ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hτ'_cont : ContinuousOn (deriv τ) I := fun s hs =>
    (contDiffAt_deriv_one_of_two (hτ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs))).continuousAt.continuousWithinAt
  have hc_hasDeriv : ∀ s ∈ I, HasDerivAt c (deriv τ s • A0.mulVec (c s)) s := by
    intro s hs
    have hd1 : HasDerivAt (traj x₀) (A0.mulVec (traj x₀ (τ s))) (τ s) := hasDerivAt_traj x₀ (τ s)
    have hd2 : HasDerivAt τ (deriv τ s) s := (hτ_diff s hs).hasDerivAt
    exact hd1.scomp s hd2
  have hc_comp_deriv : ∀ s ∈ I, ∀ j : Fin 3,
      deriv (fun u => c u j) s = deriv τ s * (A0.mulVec (c s)) j := by
    intro s hs j
    have hpi := (hasDerivAt_pi.mp (hc_hasDeriv s hs)) j
    simpa [Pi.smul_apply, smul_eq_mul] using hpi.deriv
  have hc_comp_hasDeriv2 : ∀ s ∈ I, ∀ j : Fin 3,
      HasDerivAt (fun u => deriv (fun v => c v j) u) (iteratedDeriv 2 (fun u => c u j) s) s := by
    intro s hs j
    have hcd2 : ContDiffAt ℝ 2 (fun u => c u j) s :=
      ((contDiff_apply ℝ ℝ j).contDiffAt.comp s (hc_geod.1.contDiffAt (isOpen_Ioo.mem_nhds hs)))
    have hd_cd1 : ContDiffAt ℝ 1 (deriv (fun u => c u j)) s := contDiffAt_deriv_one_of_two hcd2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd_cd1.differentiableAt (by norm_num)).hasDerivAt
  -- Canonical momentum `p m s = ∑ j, g (c s) m j * c'_j(s)`.
  let p : Fin 3 → ℝ → ℝ := fun m s => ∑ j : Fin 3, g (c s) m j * deriv (fun u => c u j) s
  have hp_hasDeriv : ∀ s ∈ I, ∀ m : Fin 3,
      HasDerivAt (p m)
        ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv m (fun y => g y i j) (c s) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s) s := by
    intro s hs m
    have hcs_ne : c s ≠ 0 := hc_geod.2.1 s hs
    have hterm : ∀ j : Fin 3,
        HasDerivAt (fun u => g (c u) m j * deriv (fun v => c v j) u)
          ((∑ i : Fin 3, partialDeriv i (fun y => g y m j) (c s) * deriv (fun u => c u i) s) *
              deriv (fun u => c u j) s +
            g (c s) m j * iteratedDeriv 2 (fun u => c u j) s) s := by
      intro j
      have h1 : HasDerivAt (fun u => g (c u) m j)
          (∑ i : Fin 3, partialDeriv i (fun y => g y m j) (c s) * (deriv τ s * (A0.mulVec (c s)) i)) s := by
        simpa [Pi.smul_apply, smul_eq_mul] using
          hasDerivAt_comp_vec (g_diffAt g hg hcs_ne m j) (hc_hasDeriv s hs)
      simp_rw [← hc_comp_deriv s hs] at h1
      exact h1.mul (hc_comp_hasDeriv2 s hs j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    have hgeod_eq := hc_geod.2.2 s hs m
    have hval : (∑ j : Fin 3,
        ((∑ i : Fin 3, partialDeriv i (fun y => g y m j) (c s) * deriv (fun u => c u i) s) *
            deriv (fun u => c u j) s +
          g (c s) m j * iteratedDeriv 2 (fun u => c u j) s)) =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv m (fun y => g y i j) (c s) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s := by
      unfold christoffelLower at hgeod_eq
      simp only [Fin.sum_univ_three] at hgeod_eq ⊢
      linarith
    rwa [hval] at hsum
  -- Kinetic energy `E s = ∑ m, p m s * c'_m(s)` is constant on `I = Ioo (-ε) ε`.
  let E : ℝ → ℝ := fun s => ∑ m : Fin 3, p m s * deriv (fun u => c u m) s
  have hE_hasDeriv : ∀ s ∈ I, HasDerivAt E 0 s := by
    intro s hs
    have hcs_ne : c s ≠ 0 := hc_geod.2.1 s hs
    have hsymm := hg.2.1 (c s) hcs_ne
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (hp_hasDeriv s hs m).mul (hc_comp_hasDeriv2 s hs m)
    have hgeod0 : (∑ j : Fin 3, g (c s) 0 j * iteratedDeriv 2 (fun u => c u j) s) +
        (∑ i : Fin 3, ∑ j : Fin 3, christoffelLower g (c s) 0 i j *
          deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0 := hc_geod.2.2 s hs 0
    have hgeod1 : (∑ j : Fin 3, g (c s) 1 j * iteratedDeriv 2 (fun u => c u j) s) +
        (∑ i : Fin 3, ∑ j : Fin 3, christoffelLower g (c s) 1 i j *
          deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0 := hc_geod.2.2 s hs 1
    have hgeod2 : (∑ j : Fin 3, g (c s) 2 j * iteratedDeriv 2 (fun u => c u j) s) +
        (∑ i : Fin 3, ∑ j : Fin 3, christoffelLower g (c s) 2 i j *
          deriv (fun u => c u i) s * deriv (fun u => c u j) s) = 0 := hc_geod.2.2 s hs 2
    have hgsymm_d : ∀ m i j : Fin 3,
        partialDeriv m (fun y => g y i j) (c s) = partialDeriv m (fun y => g y j i) (c s) := by
      intro m i j
      have hev : (fun y => g y i j) =ᶠ[𝓝 (c s)] fun y => g y j i :=
        Filter.mem_of_superset (isOpen_punctured3.mem_nhds hcs_ne) fun y hy => hg.2.1 y hy i j
      unfold partialDeriv; rw [hev.fderiv_eq]
    have hval : (∑ m : Fin 3,
        (((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
            partialDeriv m (fun y => g y i j) (c s) *
              deriv (fun u => c u i) s * deriv (fun u => c u j) s) *
            deriv (fun u => c u m) s +
          p m s * iteratedDeriv 2 (fun u => c u m) s)) = 0 := by
      unfold christoffelLower at hgeod0 hgeod1 hgeod2
      dsimp only [p]
      simp only [Fin.sum_univ_three] at hgeod0 hgeod1 hgeod2 ⊢
      have h01 := hsymm 0 1
      have h02 := hsymm 0 2
      have h12 := hsymm 1 2
      have hd01 := fun m => hgsymm_d m 0 1
      have hd02 := fun m => hgsymm_d m 0 2
      have hd12 := fun m => hgsymm_d m 1 2
      simp only [h01, h02, h12, hd01 0, hd01 1, hd01 2, hd02 0, hd02 1, hd02 2,
        hd12 0, hd12 1, hd12 2] at hgeod0 hgeod1 hgeod2 ⊢
      linear_combination
        deriv (fun u => c u 0) s * hgeod0 +
        deriv (fun u => c u 1) s * hgeod1 +
        deriv (fun u => c u 2) s * hgeod2
    rwa [hval] at hsum
  have hE_eq : ∀ s ∈ I, E s = (deriv τ s) ^ 2 * (lam g (c s)) ^ 2 := by
    intro s hs
    have hcs_ne : c s ≠ 0 := hc_geod.2.1 s hs
    dsimp only [E, p, lam]
    rw [Real.sq_sqrt (quadForm_pos g hg hcs_ne).le]
    dsimp only [quadForm]
    simp_rw [hc_comp_deriv s hs]
    simp only [Fin.sum_univ_three]
    ring
  have hE_const : ∀ s ∈ I, E s = E 0 := fun s hs =>
    is_const_on_Ioo_of_hasDerivAt_zero hE_hasDeriv h0I hs
  have hE0_pos : 0 < E 0 := by
    rw [hE_eq 0 h0I, hc0]
    exact mul_pos (sq_pos_of_ne_zero (hτ'_ne 0 h0I)) (pow_pos (lam_pos g hg hx₀) 2)
  let α : ℝ := Real.sqrt (E 0)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hE0_pos
  let σ : ℝ := if 0 < deriv τ 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_pos : ∀ s ∈ I, 0 < σ * deriv τ s := by
    intro s hs
    have hsub : uIcc 0 s ⊆ I := uIcc_subset_Ioo_of_mem h0I hs
    have hcont : ContinuousOn (deriv τ) (uIcc 0 s) := hτ'_cont.mono hsub
    dsimp only [σ]
    split_ifs with h0pos
    · rw [one_mul]
      by_contra hle
      have hneg : deriv τ s < 0 := lt_of_le_of_ne (not_lt.mp hle) (hτ'_ne s hs)
      have h0mem : (0 : ℝ) ∈ uIcc (deriv τ 0) (deriv τ s) := by
        rw [mem_uIcc]; exact Or.inr ⟨hneg.le, h0pos.le⟩
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hcont h0mem
      exact hτ'_ne u (hsub hu) hu0
    · rw [neg_one_mul, neg_pos]
      have h0neg : deriv τ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0pos) (hτ'_ne 0 h0I)
      by_contra hge
      have hpos : 0 < deriv τ s := lt_of_le_of_ne (not_lt.mp hge) (hτ'_ne s hs).symm
      have h0mem : (0 : ℝ) ∈ uIcc (deriv τ 0) (deriv τ s) := by
        rw [mem_uIcc]; exact Or.inl ⟨h0neg.le, hpos.le⟩
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hcont h0mem
      exact hτ'_ne u (hsub hu) hu0
  have hτ'_eq : ∀ s ∈ I, deriv τ s = (σ * α) * (lam g (c s))⁻¹ := by
    intro s hs
    have hcs_ne : c s ≠ 0 := hc_geod.2.1 s hs
    have hlam_pos := lam_pos g hg hcs_ne
    have hsq : (σ * deriv τ s * lam g (c s)) ^ 2 = α ^ 2 := by
      rw [Real.sq_sqrt hE0_pos.le, ← hE_const s hs, hE_eq s hs]
      calc (σ * deriv τ s * lam g (c s)) ^ 2 = σ ^ 2 * (deriv τ s ^ 2 * lam g (c s) ^ 2) := by ring
        _ = 1 * (deriv τ s ^ 2 * lam g (c s) ^ 2) := by rw [hσ_sq]
        _ = deriv τ s ^ 2 * lam g (c s) ^ 2 := one_mul _
    have hpos_lhs : 0 < σ * deriv τ s * lam g (c s) := mul_pos (hσ_pos s hs) hlam_pos
    have heq : σ * deriv τ s * lam g (c s) = α := by nlinarith
    have hmul : deriv τ s = σ * (σ * deriv τ s) := by
      calc deriv τ s = 1 * deriv τ s := (one_mul _).symm
        _ = σ ^ 2 * deriv τ s := by rw [hσ_sq]
        _ = σ * (σ * deriv τ s) := by ring
    rw [hmul]
    have hdiv : σ * deriv τ s = α * (lam g (c s))⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hlam_pos.ne').mpr heq
    rw [hdiv]; ring
  have hp_eq_omega : p k =ᶠ[𝓝 0] fun s => (σ * α) * omega g (c s) k := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0I) fun s hs => ?_
    show p k s = (σ * α) * omega g (c s) k
    dsimp only [p, omega, Uvec]
    simp_rw [hc_comp_deriv s hs, hτ'_eq s hs]
    simp only [Fin.sum_univ_three]
    ring
  have h1 := hp_hasDeriv 0 h0I k
  have h2 : HasDerivAt (fun s => (σ * α) * omega g (c s) k)
      ((σ * α) * ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ *
        ((σ * α) * Uvec g x₀ j)) 0 := by
    have hcd0 : HasDerivAt c ((σ * α) • Uvec g x₀) 0 := by
      have hraw := hc_hasDeriv 0 h0I
      rw [hc0, hτ'_eq 0 h0I, hc0] at hraw
      convert hraw using 1
      ext j; simp [Uvec, Pi.smul_apply, smul_eq_mul]; ring
    have hω_d : DifferentiableAt ℝ (fun y => omega g y k) (c 0) := by
      rw [hc0]; exact omega_diffAt g hg hx₀ k
    have hcomp := hasDerivAt_comp_vec hω_d hcd0
    rw [hc0] at hcomp
    simpa [Pi.smul_apply, smul_eq_mul] using hcomp.const_mul (σ * α)
  have h1' : HasDerivAt (p k)
      ((σ * α) * ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ *
        ((σ * α) * Uvec g x₀ j)) 0 :=
    h2.congr_of_eventuallyEq hp_eq_omega
  have hder_eq := h1.unique h1'
  rw [hc0] at hder_eq
  have hσα_sq : (σ * α) ^ 2 = α ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
  have hLHS_eq : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv k (fun y => g y i j) x₀ *
        deriv (fun u => c u i) 0 * deriv (fun u => c u j) 0 =
      α ^ 2 * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv k (fun y => g y i j) x₀ * Uvec g x₀ i * Uvec g x₀ j) := by
    simp_rw [hc_comp_deriv 0 h0I, hτ'_eq 0 h0I, hc0]
    unfold Uvec
    simp only [Fin.sum_univ_three]
    rw [← hσα_sq]
    ring
  have hRHS_eq : (σ * α) * ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ *
        ((σ * α) * Uvec g x₀ j) =
      α ^ 2 * ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ * Uvec g x₀ j := by
    simp only [Fin.sum_univ_three]
    rw [← hσα_sq]
    ring
  rw [hLHS_eq, hRHS_eq] at hder_eq
  have hcancel : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv k (fun y => g y i j) x₀ * Uvec g x₀ i * Uvec g x₀ j =
      ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ * Uvec g x₀ j :=
    mul_left_cancel₀ (pow_pos hα_pos 2).ne' hder_eq
  have hU_eq : ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x₀ * Uvec g x₀ j =
      ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x₀ * Uvec g x₀ j := by
    rw [← hcancel, partialDeriv_omega_dot_Uvec g hg hx₀ k]
  have hlam_ne : lam g x₀ ≠ 0 := (lam_pos g hg hx₀).ne'
  have hconv : ∀ (f : Fin 3 → ℝ),
      ∑ j : Fin 3, f j * (A0.mulVec x₀) j = lam g x₀ * ∑ j : Fin 3, f j * Uvec g x₀ j := by
    intro f
    unfold Uvec
    simp only [Fin.sum_univ_three]
    field_simp [hlam_ne]
  rw [hconv, hconv, hU_eq]

/-! ### Section 4: Circulation integral `I(r, z)` and Stokes contradiction -/

/-- Circle parametrization `circ r z θ = (r cos θ, r sin θ, z)`. -/
private noncomputable def circ (r z θ : ℝ) : Fin 3 → ℝ :=
  ![r * Real.cos θ, r * Real.sin θ, z]

private lemma circ_ne_zero_of_r_pos {r : ℝ} (hr : 0 < r) (z θ : ℝ) : circ r z θ ≠ 0 := by
  intro h0
  have h00 : circ r z θ 0 = 0 := congrFun h0 0
  have h01 : circ r z θ 1 = 0 := congrFun h0 1
  simp only [circ, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have hsq : r ^ 2 = 0 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      ring
    rw [h00, h01, hcs, mul_one] at this
    linarith
  nlinarith

private lemma circ_ne_zero_of_z_ne {z : ℝ} (hz : z ≠ 0) (r θ : ℝ) : circ r z θ ≠ 0 := by
  intro h0
  have h02 : circ r z θ 2 = 0 := congrFun h0 2
  simp only [circ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h02
  exact hz h02

private lemma continuous_circ_theta (r z : ℝ) : Continuous (fun θ => circ r z θ) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> dsimp only [circ]
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin
  · exact continuous_const

private lemma continuous_circ_r_theta (z : ℝ) : Continuous (fun p : ℝ × ℝ => circ p.1 z p.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> dsimp only [circ]
  · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
  · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
  · exact continuous_const

private lemma continuous_circ_z_theta (r : ℝ) : Continuous (fun p : ℝ × ℝ => circ r p.1 p.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> dsimp only [circ]
  · exact continuous_const.mul (Real.continuous_cos.comp continuous_snd)
  · exact continuous_const.mul (Real.continuous_sin.comp continuous_snd)
  · exact continuous_fst

/-- Circulation integral of `ω` around the horizontal circle `{(r cos θ, r sin θ, z)}`. -/
private noncomputable def circInt (r z : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (omega g (circ r z θ) 0 * (-r * Real.sin θ) + omega g (circ r z θ) 1 * (r * Real.cos θ))

/-- Radial derivative integrand of `circInt g r 0`. -/
private noncomputable def circIntDr (r θ : ℝ) : ℝ :=
  (partialDeriv 0 (fun y => omega g y 0) (circ r 0 θ) * Real.cos θ +
   partialDeriv 1 (fun y => omega g y 0) (circ r 0 θ) * Real.sin θ) * (-r * Real.sin θ) +
  omega g (circ r 0 θ) 0 * (-Real.sin θ) +
  ((partialDeriv 0 (fun y => omega g y 1) (circ r 0 θ) * Real.cos θ +
    partialDeriv 1 (fun y => omega g y 1) (circ r 0 θ) * Real.sin θ) * (r * Real.cos θ) +
   omega g (circ r 0 θ) 1 * Real.cos θ)

private lemma continuousOn_circIntDr (hg : IsSmoothRiemannianMetric g) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousOn (fun p : ℝ × ℝ => circIntDr g p.1 p.2) (Icc (r₀ / 2) (r₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ => circ p.1 0 p.2)
      (Icc (r₀ / 2) (r₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) := (continuous_circ_r_theta 0).continuousOn
  have hmem : MapsTo (fun p : ℝ × ℝ => circ p.1 0 p.2)
      (Icc (r₀ / 2) (r₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) (puncturedSpace 3) :=
    fun p hp => circ_ne_zero_of_r_pos (lt_of_lt_of_le (by linarith) hp.1.1) 0 p.2
  have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp hmap hmem
  have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp hmap hmem
  have hd00 := (partialDeriv_omega_continuousOn g hg 0 0).comp hmap hmem
  have hd10 := (partialDeriv_omega_continuousOn g hg 1 0).comp hmap hmem
  have hd01 := (partialDeriv_omega_continuousOn g hg 0 1).comp hmap hmem
  have hd11 := (partialDeriv_omega_continuousOn g hg 1 1).comp hmap hmem
  have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2)
      (Icc (r₀ / 2) (r₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2)
      (Icc (r₀ / 2) (r₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hr_c : ContinuousOn (fun p : ℝ × ℝ => p.1)
      (Icc (r₀ / 2) (r₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) :=
    continuous_fst.continuousOn
  unfold circIntDr
  exact (((hd00.mul hcos).add (hd10.mul hsin)).mul (hr_c.neg.mul hsin)).add (hω0.mul hsin.neg)
    |>.add ((((hd01.mul hcos).add (hd11.mul hsin)).mul (hr_c.mul hcos)).add (hω1.mul hcos))

private lemma continuous_circIntDr_theta (hg : IsSmoothRiemannianMetric g) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Continuous (fun θ => circIntDr g r₀ θ) := by
  have hmap : Continuous (fun θ => circ r₀ 0 θ) := continuous_circ_theta r₀ 0
  have hmem : ∀ θ, circ r₀ 0 θ ∈ puncturedSpace 3 := fun θ => circ_ne_zero_of_r_pos hr₀ 0 θ
  have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hmap hmem
  have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hmap hmem
  have hd00 := (partialDeriv_omega_continuousOn g hg 0 0).comp_continuous hmap hmem
  have hd10 := (partialDeriv_omega_continuousOn g hg 1 0).comp_continuous hmap hmem
  have hd01 := (partialDeriv_omega_continuousOn g hg 0 1).comp_continuous hmap hmem
  have hd11 := (partialDeriv_omega_continuousOn g hg 1 1).comp_continuous hmap hmem
  unfold circIntDr
  exact (((hd00.mul Real.continuous_cos).add (hd10.mul Real.continuous_sin)).mul
    (continuous_const.mul Real.continuous_sin)).add (hω0.mul Real.continuous_sin.neg)
    |>.add ((((hd01.mul Real.continuous_cos).add (hd11.mul Real.continuous_sin)).mul
      (continuous_const.mul Real.continuous_cos)).add (hω1.mul Real.continuous_cos))

private lemma hasDerivAt_antideriv_r (hg : IsSmoothRiemannianMetric g)
    (hPDE : ∀ x ≠ 0, ∀ k : Fin 3,
      ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x * (A0.mulVec x) j =
        ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x * (A0.mulVec x) j)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (θ : ℝ) :
    HasDerivAt (fun u => omega g (circ r₀ 0 u) 0 * Real.cos u + omega g (circ r₀ 0 u) 1 * Real.sin u)
      (circIntDr g r₀ θ) θ := by
  have hc_ne : circ r₀ 0 θ ≠ 0 := circ_ne_zero_of_r_pos hr₀ 0 θ
  have hcirc_d : HasDerivAt (fun u => circ r₀ 0 u) ![-r₀ * Real.sin θ, r₀ * Real.cos θ, 0] θ := by
    rw [hasDerivAt_pi]; intro i
    match i with
    | 0 =>
      have h0 : HasDerivAt (fun u => r₀ * Real.cos u) (r₀ * -Real.sin θ) θ :=
        (Real.hasDerivAt_cos θ).const_mul r₀
      rw [show r₀ * -Real.sin θ = -r₀ * Real.sin θ by ring] at h0
      exact h0
    | 1 => exact (Real.hasDerivAt_sin θ).const_mul r₀
    | 2 => exact hasDerivAt_const θ (0 : ℝ)
  have hω0 : HasDerivAt (fun u => omega g (circ r₀ 0 u) 0)
      (partialDeriv 0 (fun y => omega g y 0) (circ r₀ 0 θ) * (-r₀ * Real.sin θ) +
       partialDeriv 1 (fun y => omega g y 0) (circ r₀ 0 θ) * (r₀ * Real.cos θ)) θ := by
    have h := hasDerivAt_comp_vec (c := fun u => circ r₀ 0 u) (omega_diffAt g hg hc_ne 0) hcirc_d
    simpa [Fin.sum_univ_three] using h
  have hω1 : HasDerivAt (fun u => omega g (circ r₀ 0 u) 1)
      (partialDeriv 0 (fun y => omega g y 1) (circ r₀ 0 θ) * (-r₀ * Real.sin θ) +
       partialDeriv 1 (fun y => omega g y 1) (circ r₀ 0 θ) * (r₀ * Real.cos θ)) θ := by
    have h := hasDerivAt_comp_vec (c := fun u => circ r₀ 0 u) (omega_diffAt g hg hc_ne 1) hcirc_d
    simpa [Fin.sum_univ_three] using h
  have hdG := (hω0.mul (Real.hasDerivAt_cos θ)).add (hω1.mul (Real.hasDerivAt_sin θ))
  have hp0 := hPDE (circ r₀ 0 θ) hc_ne 0
  have hp1 := hPDE (circ r₀ 0 θ) hc_ne 1
  have hc0 : circ r₀ 0 θ 0 = r₀ * Real.cos θ := rfl
  have hc1 : circ r₀ 0 θ 1 = r₀ * Real.sin θ := rfl
  have hc2 : circ r₀ 0 θ 2 = 0 := rfl
  simp only [Fin.sum_univ_three, A0_mulVec_0, A0_mulVec_1, A0_mulVec_2, hc0, hc1, hc2,
    mul_zero, add_zero] at hp0 hp1
  set d01 := partialDeriv 0 (fun y => omega g y 1) (circ r₀ 0 θ)
  set d10 := partialDeriv 1 (fun y => omega g y 0) (circ r₀ 0 θ)
  have hA : (d10 - d01) * (r₀ * Real.cos θ) = 0 := by linarith
  have hB : (d10 - d01) * (r₀ * Real.sin θ) = 0 := by linarith
  have hcurl : r₀ * (d01 - d10) = 0 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have h1 : r₀ * (d01 - d10) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) =
        -Real.cos θ * ((d10 - d01) * (r₀ * Real.cos θ)) -
        Real.sin θ * ((d10 - d01) * (r₀ * Real.sin θ)) := by ring
    rw [hcs, mul_one, hA, hB] at h1
    linarith
  have heq : ((partialDeriv 0 (fun y => omega g y 0) (circ r₀ 0 θ) * (-r₀ * Real.sin θ) +
        d10 * (r₀ * Real.cos θ)) * Real.cos θ + omega g (circ r₀ 0 θ) 0 * -Real.sin θ) +
      ((d01 * (-r₀ * Real.sin θ) +
        partialDeriv 1 (fun y => omega g y 1) (circ r₀ 0 θ) * (r₀ * Real.cos θ)) * Real.sin θ +
        omega g (circ r₀ 0 θ) 1 * Real.cos θ) = circIntDr g r₀ θ := by
    unfold circIntDr
    have hcs := Real.cos_sq_add_sin_sq θ
    have hdiff : ((partialDeriv 0 (fun y => omega g y 0) (circ r₀ 0 θ) * Real.cos θ +
        d10 * Real.sin θ) * (-r₀ * Real.sin θ) + omega g (circ r₀ 0 θ) 0 * -Real.sin θ +
        ((d01 * Real.cos θ + partialDeriv 1 (fun y => omega g y 1) (circ r₀ 0 θ) * Real.sin θ) *
          (r₀ * Real.cos θ) + omega g (circ r₀ 0 θ) 1 * Real.cos θ)) -
      (((partialDeriv 0 (fun y => omega g y 0) (circ r₀ 0 θ) * (-r₀ * Real.sin θ) +
        d10 * (r₀ * Real.cos θ)) * Real.cos θ + omega g (circ r₀ 0 θ) 0 * -Real.sin θ) +
       ((d01 * (-r₀ * Real.sin θ) +
        partialDeriv 1 (fun y => omega g y 1) (circ r₀ 0 θ) * (r₀ * Real.cos θ)) * Real.sin θ +
        omega g (circ r₀ 0 θ) 1 * Real.cos θ)) =
      r₀ * (d01 - d10) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [hcs, mul_one, hcurl] at hdiff
    linarith
  rwa [heq] at hdG

/-- Derivative of `r ↦ circInt g r 0` vanishes for all `r > 0`. -/
private lemma hasDerivAt_circInt_r_zero (hg : IsSmoothRiemannianMetric g)
    (hPDE : ∀ x ≠ 0, ∀ k : Fin 3,
      ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x * (A0.mulVec x) j =
        ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x * (A0.mulVec x) j)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    HasDerivAt (fun r => circInt g r 0) 0 r₀ := by
  let F : ℝ → ℝ → ℝ := fun r θ =>
    omega g (circ r 0 θ) 0 * (-r * Real.sin θ) + omega g (circ r 0 θ) 1 * (r * Real.cos θ)
  let s : Set ℝ := Icc (r₀ / 2) (r₀ + 1)
  have hs_nhds : s ∈ 𝓝 r₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_deriv : ∀ r ∈ s, ∀ θ : ℝ, HasDerivAt (fun u => F u θ) (circIntDr g r θ) r := by
    intro r hr θ
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr.1
    have hc_ne : circ r 0 θ ≠ 0 := circ_ne_zero_of_r_pos hr_pos 0 θ
    have hcirc_d : HasDerivAt (fun u => circ u 0 θ) ![Real.cos θ, Real.sin θ, 0] r := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp only [circ]
      · simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
      · simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
      · exact hasDerivAt_const r (0 : ℝ)
    have hω0 : HasDerivAt (fun u => omega g (circ u 0 θ) 0)
        (partialDeriv 0 (fun y => omega g y 0) (circ r 0 θ) * Real.cos θ +
         partialDeriv 1 (fun y => omega g y 0) (circ r 0 θ) * Real.sin θ) r := by
      have h := hasDerivAt_comp_vec (c := fun u => circ u 0 θ) (omega_diffAt g hg hc_ne 0) hcirc_d
      simpa [Fin.sum_univ_three] using h
    have hω1 : HasDerivAt (fun u => omega g (circ u 0 θ) 1)
        (partialDeriv 0 (fun y => omega g y 1) (circ r 0 θ) * Real.cos θ +
         partialDeriv 1 (fun y => omega g y 1) (circ r 0 θ) * Real.sin θ) r := by
      have h := hasDerivAt_comp_vec (c := fun u => circ u 0 θ) (omega_diffAt g hg hc_ne 1) hcirc_d
      simpa [Fin.sum_univ_three] using h
    have hlin0 : HasDerivAt (fun u => -u * Real.sin θ) (-Real.sin θ) r := by
      simpa using ((hasDerivAt_id r).neg).mul_const (Real.sin θ)
    have hlin1 : HasDerivAt (fun u => u * Real.cos θ) (Real.cos θ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    exact (hω0.mul hlin0).add (hω1.mul hlin1)
  have hF_cont : ∀ r, 0 < r → Continuous (F r) := by
    intro r hr
    have hcirc_c := continuous_circ_theta r 0
    have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hcirc_c
      (fun θ => circ_ne_zero_of_r_pos hr 0 θ)
    have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hcirc_c
      (fun θ => circ_ne_zero_of_r_pos hr 0 θ)
    exact (hω0.mul (continuous_const.mul Real.continuous_sin)).add
      (hω1.mul (continuous_const.mul Real.continuous_cos))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_circIntDr g hg hr₀)
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := F) (F' := circIntDr g) (bound := fun _ => M)
    hs_nhds
    (Filter.mem_of_superset hs_nhds fun r hr =>
      (hF_cont r (lt_of_lt_of_le (by linarith) hr.1)).aestronglyMeasurable)
    ((hF_cont r₀ hr₀).intervalIntegrable 0 (2 * Real.pi))
    (continuous_circIntDr_theta g hg hr₀).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ r hr => by
      rw [Set.uIoc_of_le (by positivity)] at hθ
      exact hM (r, θ) ⟨hr, Ioc_subset_Icc_self hθ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ r hr => hF_deriv r hr θ)
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), circIntDr g r₀ θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_antideriv_r g hg hPDE hr₀ θ) hleib.1]
    have hcirc2pi : circ r₀ 0 (2 * Real.pi) = circ r₀ 0 0 := by
      ext i; fin_cases i <;> simp [circ]
    simp [hcirc2pi]
  simpa [circInt, F, hint0] using hleib.2

/-- Vertical derivative integrand of `circInt g r z`. -/
private noncomputable def circIntDz (r z θ : ℝ) : ℝ :=
  partialDeriv 2 (fun y => omega g y 0) (circ r z θ) * (-r * Real.sin θ) +
  partialDeriv 2 (fun y => omega g y 1) (circ r z θ) * (r * Real.cos θ)

private lemma continuousOn_circIntDz (hg : IsSmoothRiemannianMetric g) {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => circIntDz g r p.1 p.2)
      (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ => circ r p.1 p.2)
      (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) := (continuous_circ_z_theta r).continuousOn
  have hmem : MapsTo (fun p : ℝ × ℝ => circ r p.1 p.2)
      (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) (puncturedSpace 3) :=
    fun p _ => circ_ne_zero_of_r_pos hr p.1 p.2
  have hd20 := (partialDeriv_omega_continuousOn g hg 2 0).comp hmap hmem
  have hd21 := (partialDeriv_omega_continuousOn g hg 2 1).comp hmap hmem
  have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2)
      (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2)
      (Icc (z₀ - 1) (z₀ + 1) ×ˢ Icc 0 (2 * Real.pi)) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  unfold circIntDz
  exact (hd20.mul (continuousOn_const.mul hsin)).add (hd21.mul (continuousOn_const.mul hcos))

private lemma continuous_circIntDz_theta (hg : IsSmoothRiemannianMetric g) {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ) : Continuous (fun θ => circIntDz g r z₀ θ) := by
  have hmap := continuous_circ_theta r z₀
  have hmem : ∀ θ, circ r z₀ θ ∈ puncturedSpace 3 := fun θ => circ_ne_zero_of_r_pos hr z₀ θ
  have hd20 := (partialDeriv_omega_continuousOn g hg 2 0).comp_continuous hmap hmem
  have hd21 := (partialDeriv_omega_continuousOn g hg 2 1).comp_continuous hmap hmem
  unfold circIntDz
  exact (hd20.mul (continuous_const.mul Real.continuous_sin)).add
    (hd21.mul (continuous_const.mul Real.continuous_cos))

/-- Derivative of `z ↦ circInt g r z` vanishes for all `z ∈ ℝ` (for fixed `r > 0`). -/
private lemma hasDerivAt_circInt_z (hg : IsSmoothRiemannianMetric g)
    (hPDE : ∀ x ≠ 0, ∀ k : Fin 3,
      ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x * (A0.mulVec x) j =
        ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x * (A0.mulVec x) j)
    {r : ℝ} (hr : 0 < r) (z₀ : ℝ) :
    HasDerivAt (fun z => circInt g r z) 0 z₀ := by
  let F : ℝ → ℝ → ℝ := fun z θ =>
    omega g (circ r z θ) 0 * (-r * Real.sin θ) + omega g (circ r z θ) 1 * (r * Real.cos θ)
  let s : Set ℝ := Icc (z₀ - 1) (z₀ + 1)
  have hs_nhds : s ∈ 𝓝 z₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_deriv : ∀ z ∈ s, ∀ θ : ℝ, HasDerivAt (fun u => F u θ) (circIntDz g r z θ) z := by
    intro z _ θ
    have hc_ne : circ r z θ ≠ 0 := circ_ne_zero_of_r_pos hr z θ
    have hcirc_d : HasDerivAt (fun u => circ r u θ) ![0, 0, 1] z := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp only [circ]
      · exact hasDerivAt_const z (r * Real.cos θ)
      · exact hasDerivAt_const z (r * Real.sin θ)
      · exact hasDerivAt_id z
    have hω0 : HasDerivAt (fun u => omega g (circ r u θ) 0)
        (partialDeriv 2 (fun y => omega g y 0) (circ r z θ)) z := by
      have h := hasDerivAt_comp_vec (c := fun u => circ r u θ) (omega_diffAt g hg hc_ne 0) hcirc_d
      simpa [Fin.sum_univ_three] using h
    have hω1 : HasDerivAt (fun u => omega g (circ r u θ) 1)
        (partialDeriv 2 (fun y => omega g y 1) (circ r z θ)) z := by
      have h := hasDerivAt_comp_vec (c := fun u => circ r u θ) (omega_diffAt g hg hc_ne 1) hcirc_d
      simpa [Fin.sum_univ_three] using h
    exact (hω0.mul_const (-r * Real.sin θ)).add (hω1.mul_const (r * Real.cos θ))
  have hF_cont : ∀ z : ℝ, Continuous (F z) := by
    intro z
    have hcirc_c := continuous_circ_theta r z
    have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hcirc_c
      (fun θ => circ_ne_zero_of_r_pos hr z θ)
    have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hcirc_c
      (fun θ => circ_ne_zero_of_r_pos hr z θ)
    exact (hω0.mul (continuous_const.mul Real.continuous_sin)).add
      (hω1.mul (continuous_const.mul Real.continuous_cos))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_circIntDz g hg hr z₀)
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := F) (F' := circIntDz g r) (bound := fun _ => M)
    hs_nhds
    (Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
    ((hF_cont z₀).intervalIntegrable 0 (2 * Real.pi))
    (continuous_circIntDz_theta g hg hr z₀).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ z hz => by
      rw [Set.uIoc_of_le (by positivity)] at hθ
      exact hM (z, θ) ⟨hz, Ioc_subset_Icc_self hθ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ z hz => hF_deriv z hz θ)
  let H : ℝ → ℝ := fun θ => omega g (circ r z₀ θ) 2
  have hH_deriv : ∀ θ : ℝ, HasDerivAt H (circIntDz g r z₀ θ) θ := by
    intro θ
    have hc_ne : circ r z₀ θ ≠ 0 := circ_ne_zero_of_r_pos hr z₀ θ
    have hcirc_d : HasDerivAt (fun u => circ r z₀ u) ![-r * Real.sin θ, r * Real.cos θ, 0] θ := by
      rw [hasDerivAt_pi]; intro i
      match i with
      | 0 =>
        have h0 : HasDerivAt (fun u => r * Real.cos u) (r * -Real.sin θ) θ :=
          (Real.hasDerivAt_cos θ).const_mul r
        rw [show r * -Real.sin θ = -r * Real.sin θ by ring] at h0
        exact h0
      | 1 => exact (Real.hasDerivAt_sin θ).const_mul r
      | 2 => exact hasDerivAt_const θ z₀
    have hH := hasDerivAt_comp_vec (c := fun u => circ r z₀ u) (omega_diffAt g hg hc_ne 2) hcirc_d
    have hp2 := hPDE (circ r z₀ θ) hc_ne 2
    have hc0 : circ r z₀ θ 0 = r * Real.cos θ := rfl
    have hc1 : circ r z₀ θ 1 = r * Real.sin θ := rfl
    have hc2 : circ r z₀ θ 2 = z₀ := rfl
    simp only [Fin.sum_univ_three, A0_mulVec_0, A0_mulVec_1, A0_mulVec_2, hc0, hc1, hc2] at hp2
    have heq : (∑ i : Fin 3, partialDeriv i (fun y => omega g y 2) (circ r z₀ θ) *
        (![-r * Real.sin θ, r * Real.cos θ, 0] : Fin 3 → ℝ) i) = circIntDz g r z₀ θ := by
      unfold circIntDz
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      linarith
    rwa [heq] at hH
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), circIntDz g r z₀ θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hH_deriv θ) hleib.1]
    have hcirc2pi : circ r z₀ (2 * Real.pi) = circ r z₀ 0 := by
      ext i; fin_cases i <;> simp [circ]
    simp [H, hcirc2pi]
  simpa [circInt, F, hint0] using hleib.2

end MetricData

private theorem A0_not_geodesible3
    (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hg : IsSmoothRiemannianMetric g)
    (hgeod : ∀ (γ : ℝ → Fin 3 → ℝ),
      (∀ t : ℝ, γ t ∈ puncturedSpace 3) →
      (∀ t : ℝ, HasDerivAt γ (A0.mulVec (γ t)) t) →
      ∀ t₀ : ℝ, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧
        ContDiffOn ℝ 2 τ (Set.Ioo (-ε) ε) ∧
        τ 0 = t₀ ∧
        (∀ s ∈ Set.Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn (puncturedSpace 3) g (γ ∘ τ) (Set.Ioo (-ε) ε)) : False := by
  have hPDE : ∀ x ≠ 0, ∀ k : Fin 3,
      ∑ j : Fin 3, partialDeriv j (fun y => omega g y k) x *
          (A0.mulVec x) j =
        ∑ j : Fin 3, partialDeriv k (fun y => omega g y j) x *
          (A0.mulVec x) j :=
    fun x hx k => interior_prod_domega_eq_zero g hg hgeod hx k
  -- Step 1: `circInt g r 1 = circInt g 1 0` for all `r > 0`.
  have hcirc_const : ∀ r : ℝ, 0 < r →
      circInt g r 1 = circInt g 1 0 := by
    intro r hr
    have hz : circInt g r 1 = circInt g r 0 := by
      have hd : ∀ z : ℝ, HasDerivAt (fun u => circInt g r u) 0 z :=
        fun z => hasDerivAt_circInt_z g hg hPDE hr z
      exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
        (fun z => (hd z).deriv) 1 0
    have hr_eq : circInt g r 0 = circInt g 1 0 :=
      is_const_on_Ioi_of_hasDerivAt_zero
        (fun u hu => hasDerivAt_circInt_r_zero g hg hPDE hu)
        (show (1 : ℝ) ∈ Ioi 0 by norm_num) hr
    exact hz.trans hr_eq
  -- Step 2: `circInt g 1 0 > 0`.
  have hI_pos : 0 < circInt g 1 0 := by
    unfold circInt
    have hrew : (fun θ : ℝ =>
        omega g (circ 1 0 θ) 0 * (-1 * Real.sin θ) +
        omega g (circ 1 0 θ) 1 * (1 * Real.cos θ)) =
        fun θ => lam g (circ 1 0 θ) := by
      ext θ
      have hc_ne := circ_ne_zero_of_r_pos zero_lt_one 0 θ
      have hdot := omega_dot_A0_eq_lam g hg hc_ne
      simp only [Fin.sum_univ_three, A0_mulVec_0, A0_mulVec_1,
        A0_mulVec_2] at hdot
      have h0 : circ 1 0 θ 0 = Real.cos θ := by simp [circ]
      have h1 : circ 1 0 θ 1 = Real.sin θ := by simp [circ]
      have h2 : circ 1 0 θ 2 = 0 := by simp [circ]
      rw [h0, h1, h2] at hdot
      linarith
    rw [hrew]
    have hcont : Continuous (fun θ : ℝ => lam g (circ 1 0 θ)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hc_ne := circ_ne_zero_of_r_pos zero_lt_one 0 θ
      exact (lam_contDiffAt g hg hc_ne).continuousAt.comp
        (continuous_circ_theta 1 0).continuousAt
    exact intervalIntegral.integral_pos (by positivity) hcont.continuousOn
      (fun θ _ => (lam_pos g hg (circ_ne_zero_of_r_pos zero_lt_one 0 θ)).le)
      ⟨0, ⟨le_rfl, by positivity⟩,
        lam_pos g hg (circ_ne_zero_of_r_pos zero_lt_one 0 0)⟩
  -- Step 3: On the compact cylinder `r ∈ [0, 1], θ ∈ [0, 2π]` at `z = 1`, `|ω₀| + |ω₁| ≤ M`,
  -- so `circInt g r 1 ≤ 2π * M * r → 0` as `r → 0⁺`, contradicting `circInt g r 1 = circInt g 1 0 > 0`!
  have hmap : ContinuousOn (fun p : ℝ × ℝ => circ p.1 1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    (continuous_circ_r_theta 1).continuousOn
  have hmem : MapsTo (fun p : ℝ × ℝ => circ p.1 1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)) (puncturedSpace 3) :=
    fun p _ => circ_ne_zero_of_z_ne one_ne_zero p.1 p.2
  have hcont_sum : ContinuousOn
      (fun p : ℝ × ℝ => |omega g (circ p.1 1 p.2) 0| +
        |omega g (circ p.1 1 p.2) 1|)
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)) :=
    ((omega_contDiffOn g hg 0).continuousOn.comp hmap hmem).abs.add
      (((omega_contDiffOn g hg 1).continuousOn.comp hmap hmem).abs)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_sum
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  let r : ℝ := min 1 (circInt g 1 0 / (4 * Real.pi * M'))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hI_pos (by positivity))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hbound : circInt g r 1 ≤ (2 * Real.pi) * (M' * r) := by
    unfold circInt
    have hcont_r : Continuous (fun θ : ℝ =>
        omega g (circ r 1 θ) 0 * (-r * Real.sin θ) +
        omega g (circ r 1 θ) 1 * (r * Real.cos θ)) := by
      have hc := continuous_circ_theta r 1
      have h0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hc
        (fun θ => circ_ne_zero_of_z_ne one_ne_zero r θ)
      have h1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hc
        (fun θ => circ_ne_zero_of_z_ne one_ne_zero r θ)
      exact (h0.mul (continuous_const.mul Real.continuous_sin)).add
        (h1.mul (continuous_const.mul Real.continuous_cos))
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        omega g (circ r 1 θ) 0 * (-r * Real.sin θ) +
        omega g (circ r 1 θ) 1 * (r * Real.cos θ) ≤ M' * r := by
      intro θ hθ
      have hMb : |omega g (circ r 1 θ) 0| +
          |omega g (circ r 1 θ) 1| ≤ M' := by
        have := hM (r, θ) ⟨⟨hr_pos.le, hr_le1⟩, hθ⟩
        rw [Real.norm_of_nonneg (by positivity)] at this
        dsimp only [M']; linarith [le_max_left M 0]
      have hsin : |-r * Real.sin θ| ≤ r := by
        rw [abs_mul, abs_neg, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one θ)
      have hcos : |r * Real.cos θ| ≤ r := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one θ)
      calc omega g (circ r 1 θ) 0 * (-r * Real.sin θ) +
            omega g (circ r 1 θ) 1 * (r * Real.cos θ)
          ≤ |omega g (circ r 1 θ) 0 * (-r * Real.sin θ)| +
            |omega g (circ r 1 θ) 1 * (r * Real.cos θ)| :=
            add_le_add (le_abs_self _) (le_abs_self _)
        _ = |omega g (circ r 1 θ) 0| * |-r * Real.sin θ| +
            |omega g (circ r 1 θ) 1| * |r * Real.cos θ| := by
            rw [abs_mul (omega g (circ r 1 θ) 0),
                abs_mul (omega g (circ r 1 θ) 1)]
        _ ≤ |omega g (circ r 1 θ) 0| * r +
            |omega g (circ r 1 θ) 1| * r :=
            add_le_add (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
        _ = (|omega g (circ r 1 θ) 0| +
             |omega g (circ r 1 θ) 1|) * r := by ring
        _ ≤ M' * r := mul_le_mul_of_nonneg_right hMb hr_pos.le
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (omega g (circ r 1 θ) 0 * (-r * Real.sin θ) +
             omega g (circ r 1 θ) 1 * (r * Real.cos θ))
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (M' * r) :=
          intervalIntegral.integral_mono_on (by positivity)
            (hcont_r.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const hpt
      _ = (2 * Real.pi) * (M' * r) := by simp; ring
  have hlt : (2 * Real.pi) * (M' * r) < circInt g 1 0 := by
    have hr_le : r ≤ circInt g 1 0 / (4 * Real.pi * M') := min_le_right _ _
    have h1 : (2 * Real.pi) * (M' * r) ≤
        (2 * Real.pi) * (M' * (circInt g 1 0 / (4 * Real.pi * M'))) := by
      gcongr
    have h2 : (2 * Real.pi) * (M' * (circInt g 1 0 / (4 * Real.pi * M'))) =
        circInt g 1 0 / 2 := by
      field_simp [Real.pi_pos.ne', hM'_pos.ne']; norm_num
    linarith
  linarith [hcirc_const r hr_pos]

/-! ### Section 6: Holomorphic counterexample on `ℂ² \ {0}` and pullback to `ℝ³ \ {0}` -/

/-- The punctured complex plane `ℂ² \ {0}`. -/
private def U0 : Set (Fin 2 → ℂ) := {z | z ≠ 0}

private lemma isOpen_U0 : IsOpen U0 := isOpen_ne

/-- The non-vanishing linear holomorphic vector field `V₀(z₀, z₁) = (i z₀, z₁)` on `ℂ² \ {0}`. -/
private def V0 (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun k => if k = 0 then Complex.I * z 0 else z 1

private lemma V0_differentiableOn : DifferentiableOn ℂ V0 U0 := by
  have hdiff : Differentiable ℂ V0 := by
    rw [differentiable_pi]
    intro k
    fin_cases k
    · exact (differentiable_apply (0 : Fin 2)).const_mul Complex.I
    · exact differentiable_apply (1 : Fin 2)
  exact hdiff.differentiableOn

private lemma V0_ne_zero : ∀ z ∈ U0, V0 z ≠ 0 := by
  intro z hz h0
  apply hz
  ext k
  fin_cases k
  · have h := congrFun h0 0
    simp only [V0, ↓reduceIte, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  · have h := congrFun h0 1
    simpa [V0] using h

private lemma realToComplex_eq_zero_iff (x : Fin 4 → ℝ) :
    realToComplex (n := 2) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    fin_cases i
    · have := congrArg Complex.re (congrFun h 0); simpa [realToComplex] using this
    · have := congrArg Complex.im (congrFun h 0); simpa [realToComplex] using this
    · have := congrArg Complex.re (congrFun h 1); simpa [realToComplex] using this
    · have := congrArg Complex.im (congrFun h 1); simpa [realToComplex] using this
  · rintro rfl
    ext k
    fin_cases k <;> apply Complex.ext <;> simp [realToComplex]

private lemma mem_preimage_U0_iff (x : Fin 4 → ℝ) :
    x ∈ realToComplex (n := 2) ⁻¹' U0 ↔ x ≠ 0 := by
  simp [U0, realToComplex_eq_zero_iff]

/-- The linear embedding `ℝ³ ↪ ℝ⁴` sending `(y₀, y₁, y₂) ↦ (y₀, y₁, y₂, 0)`. -/
private def embed34LM : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun y := ![y 0, y 1, y 2, 0]
  map_add' y z := by ext i; fin_cases i <;> simp
  map_smul' c y := by ext i; fin_cases i <;> simp

private noncomputable def embed34 : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  embed34LM.toContinuousLinearMap

private lemma embed34_apply (y : Fin 3 → ℝ) : embed34 y = ![y 0, y 1, y 2, 0] := rfl

private lemma embed34_castSucc (y : Fin 3 → ℝ) (i : Fin 3) :
    embed34 y i.castSucc = y i := by
  fin_cases i <;> rfl

private lemma embed34_last (y : Fin 3 → ℝ) :
    embed34 y (Fin.last 3) = 0 := rfl

private lemma embed34_ne_zero {y : Fin 3 → ℝ} (hy : y ≠ 0) : embed34 y ≠ 0 := by
  intro h0
  apply hy
  ext i
  have h := congrFun h0 i.castSucc
  rw [embed34_castSucc] at h
  exact h

private lemma embed34_single (i : Fin 3) :
    embed34 (Pi.single i (1 : ℝ)) = Pi.single i.castSucc (1 : ℝ) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [embed34_apply]

private lemma realVectorField_V0_embed34 (y : Fin 3 → ℝ) :
    realVectorField V0 (embed34 y) = embed34 (A0.mulVec y) := by
  ext j
  fin_cases j
  · simp [realVectorField, complexToReal, V0, realToComplex, embed34_apply, A0_mulVec_0]
  · simp [realVectorField, complexToReal, V0, realToComplex, embed34_apply, A0_mulVec_1]
  · simp [realVectorField, complexToReal, V0, realToComplex, embed34_apply, A0_mulVec_2]
  · simp [realVectorField, complexToReal, V0, realToComplex, embed34_apply]

/-- Pullback of a metric on `ℝ⁴ \ {0}` to the invariant slice `ℝ³ \ {0} ↪ ℝ⁴ \ {0}`. -/
private noncomputable def pullbackMetric (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => g (embed34 y) i.castSucc j.castSucc

private lemma pullbackMetric_isSmoothRiemannianMetric
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsSmoothRiemannianMetricOn (realToComplex ⁻¹' U0) g) :
    IsSmoothRiemannianMetric (pullbackMetric g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact (hg.1 i.castSucc j.castSucc).comp embed34.contDiff.contDiffOn
      (fun y hy => (mem_preimage_U0_iff _).mpr (embed34_ne_zero hy))
  · intro y hy i j
    exact hg.2.1 (embed34 y) ((mem_preimage_U0_iff _).mpr (embed34_ne_zero hy))
      i.castSucc j.castSucc
  · intro y hy v hv
    have hpos := hg.2.2 (embed34 y) ((mem_preimage_U0_iff _).mpr (embed34_ne_zero hy))
      (embed34 v) (embed34_ne_zero hv)
    have hsum : (∑ i : Fin 4, ∑ j : Fin 4,
        g (embed34 y) i j * embed34 v i * embed34 v j) =
        ∑ i : Fin 3, ∑ j : Fin 3, pullbackMetric g y i j * v i * v j := by
      simp [pullbackMetric, Fin.sum_univ_four, Fin.sum_univ_three, embed34_apply]
    linarith

private lemma pullbackMetric_partialDeriv
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsSmoothRiemannianMetricOn (realToComplex ⁻¹' U0) g)
    {y : Fin 3 → ℝ} (hy : y ≠ 0) (i k j : Fin 3) :
    partialDeriv i (fun z => pullbackMetric g z k j) y =
      partialDeriv i.castSucc (fun x => g x k.castSucc j.castSucc) (embed34 y) := by
  have hopen : IsOpen (realToComplex ⁻¹' U0) := by
    have heq : (realToComplex ⁻¹' U0) = {x : Fin 4 → ℝ | x ≠ 0} := by
      ext x; exact mem_preimage_U0_iff x
    rw [heq]; exact isOpen_ne
  have hmem : embed34 y ∈ realToComplex ⁻¹' U0 := (mem_preimage_U0_iff _).mpr (embed34_ne_zero hy)
  have hf : DifferentiableAt ℝ (fun x => g x k.castSucc j.castSucc) (embed34 y) :=
    ((hg.1 k.castSucc j.castSucc).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp : HasFDerivAt ((fun x => g x k.castSucc j.castSucc) ∘ embed34)
      ((fderiv ℝ (fun x => g x k.castSucc j.castSucc) (embed34 y)).comp embed34) y :=
    hf.hasFDerivAt.comp y embed34.hasFDerivAt
  unfold partialDeriv pullbackMetric
  change fderiv ℝ ((fun x => g x k.castSucc j.castSucc) ∘ embed34) y (Pi.single i (1 : ℝ)) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, embed34_single]

private lemma pullbackMetric_christoffelLower
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsSmoothRiemannianMetricOn (realToComplex ⁻¹' U0) g)
    {y : Fin 3 → ℝ} (hy : y ≠ 0) (k i j : Fin 3) :
    christoffelLower (pullbackMetric g) y k i j =
      christoffelLower g (embed34 y) k.castSucc i.castSucc j.castSucc := by
  unfold christoffelLower
  rw [pullbackMetric_partialDeriv hg hy i k j,
      pullbackMetric_partialDeriv hg hy j k i,
      pullbackMetric_partialDeriv hg hy k i j]

private lemma pullbackMetric_geodesic
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsSmoothRiemannianMetricOn (realToComplex ⁻¹' U0) g)
    {c : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hc : IsGeodesicOn (realToComplex ⁻¹' U0) g (embed34 ∘ c) I) :
    IsGeodesicOn (puncturedSpace 3) (pullbackMetric g) c I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiffOn_pi]
    intro i
    have hcomp := (contDiffOn_pi.mp hc.1) i.castSucc
    exact hcomp.congr fun s _ => (embed34_castSucc (c s) i).symm
  · intro s hs h0
    have hne := (mem_preimage_U0_iff _).mp (hc.2.1 s hs)
    exact hne (by simp [Function.comp_apply, h0])
  · intro s hs k
    have hne3 : c s ≠ 0 := by
      intro h0
      exact (mem_preimage_U0_iff _).mp (hc.2.1 s hs) (by simp [Function.comp_apply, h0])
    have heq4 := hc.2.2 s hs k.castSucc
    have h3_zero : (fun u => (embed34 ∘ c) u (Fin.last 3)) = fun _ => (0 : ℝ) := by
      ext u; exact embed34_last (c u)
    have h3_deriv : deriv (fun u => (embed34 ∘ c) u (Fin.last 3)) s = 0 := by
      rw [h3_zero]; simp
    have h3_iter2 : iteratedDeriv 2 (fun u => (embed34 ∘ c) u (Fin.last 3)) s = 0 := by
      rw [h3_zero, iteratedDeriv_const]; simp
    have hcoord : ∀ j : Fin 3, (fun u => (embed34 ∘ c) u j.castSucc) = fun u => c u j := by
      intro j; ext u; exact embed34_castSucc (c u) j
    have hsum1 : (∑ j : Fin 4, g ((embed34 ∘ c) s) k.castSucc j *
        iteratedDeriv 2 (fun u => (embed34 ∘ c) u j) s) =
        ∑ j : Fin 3, pullbackMetric g (c s) k j * iteratedDeriv 2 (fun u => c u j) s := by
      rw [Fin.sum_univ_castSucc, h3_iter2, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoord j]; rfl
    have hsum2 : (∑ i : Fin 4, ∑ j : Fin 4,
        christoffelLower g ((embed34 ∘ c) s) k.castSucc i j *
          deriv (fun u => (embed34 ∘ c) u i) s * deriv (fun u => (embed34 ∘ c) u j) s) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          christoffelLower (pullbackMetric g) (c s) k i j *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s := by
      rw [Fin.sum_univ_castSucc]
      have hlast_i : (∑ j : Fin 4,
          christoffelLower g ((embed34 ∘ c) s) k.castSucc (Fin.last 3) j *
            deriv (fun u => (embed34 ∘ c) u (Fin.last 3)) s * deriv (fun u => (embed34 ∘ c) u j) s) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [h3_deriv, mul_zero, zero_mul]
      rw [hlast_i, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc, h3_deriv, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoord i, hcoord j, Function.comp_apply, pullbackMetric_christoffelLower hg hne3 k i j]
    rw [hsum1, hsum2] at heq4
    exact heq4

end OMA.P_mo_277389

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277389.main) := by
  intro hmain
  obtain ⟨g, hg, hgeod⟩ := hmain 2 (by norm_num)
    OMA.P_mo_277389.U0 OMA.P_mo_277389.isOpen_U0
    OMA.P_mo_277389.V0 OMA.P_mo_277389.V0_differentiableOn OMA.P_mo_277389.V0_ne_zero
  refine OMA.P_mo_277389.A0_not_geodesible3 (OMA.P_mo_277389.pullbackMetric g)
    (OMA.P_mo_277389.pullbackMetric_isSmoothRiemannianMetric hg) ?_
  intro γ hγ_ne hγ_deriv t₀
  have hΓ_mem : ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
      (OMA.P_mo_277389.embed34 ∘ γ) t ∈ OMA.S_mo_277389.realToComplex ⁻¹' OMA.P_mo_277389.U0 :=
    fun t _ => (OMA.P_mo_277389.mem_preimage_U0_iff _).mpr
      (OMA.P_mo_277389.embed34_ne_zero (hγ_ne t))
  have hΓ_deriv : ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
      HasDerivAt (OMA.P_mo_277389.embed34 ∘ γ)
        (OMA.S_mo_277389.realVectorField OMA.P_mo_277389.V0 ((OMA.P_mo_277389.embed34 ∘ γ) t)) t := by
    intro t _
    have h1 := OMA.P_mo_277389.embed34.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    simpa only [Function.comp_apply, OMA.P_mo_277389.realVectorField_V0_embed34] using h1
  obtain ⟨ε, τ, hε, hτ_cd, hτ0, _, hτ_ne, hgeo4⟩ :=
    hgeod (OMA.P_mo_277389.embed34 ∘ γ) (t₀ - 1) (t₀ + 1) (by linarith)
      hΓ_mem hΓ_deriv t₀ ⟨by linarith, by linarith⟩
  exact ⟨ε, τ, hε, hτ_cd, hτ0, hτ_ne, OMA.P_mo_277389.pullbackMetric_geodesic hg hgeo4⟩
