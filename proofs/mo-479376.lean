/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 2b4d2b373692674794be58e8b11e8cede2cd0a95).
Proof from @shubhamphal (PR #183818, commit a8db1b29f14f6f6d19b383f0c59be3d377b1c09b).
Source: https://github.com/shubhamphal/open-math-agents/blob/a8db1b29f14f6f6d19b383f0c59be3d377b1c09b/proofs/mo-479376.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_479376
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Mathoverflow479376

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A planar convex body: convex, compact, and with nonempty interior. -/
def IsConvexBody (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- An ellipse here includes its interior and boundary. -/
def IsEllipse (E : Set Plane) : Prop :=
  ∃ e : Plane ≃ᵃ[ℝ] Plane, E = e '' Metric.closedBall (0 : Plane) 1

/-- No ellipse is sandwiched between `K` and `L`. -/
def HasNoEllipseBetween (K L : Set Plane) : Prop :=
  ¬ ∃ E : Set Plane, IsEllipse E ∧ K ⊆ E ∧ E ⊆ L

/-- Central symmetry with respect to the origin. -/
def IsOriginSymmetric (K : Set Plane) : Prop :=
  ∀ x : Plane, x ∈ K ↔ -x ∈ K

/-! ### Section 1: Planar coordinates, rotations, and polar angles -/

open Real Set Metric Filter Topology
open scoped RealInnerProductSpace

private noncomputable def mk2 (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma mk2_zero (x y : ℝ) : (mk2 x y).ofLp 0 = x := rfl
@[simp] private lemma mk2_one (x y : ℝ) : (mk2 x y).ofLp 1 = y := rfl

private lemma mk2_eta (p : Plane) : mk2 (p.ofLp 0) (p.ofLp 1) = p := by
  ext i; fin_cases i <;> rfl

private lemma mk2_ext {x₁ y₁ x₂ y₂ : ℝ} (h : mk2 x₁ y₁ = mk2 x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨congrArg (fun p : Plane => p.ofLp 0) h, congrArg (fun p : Plane => p.ofLp 1) h⟩

private lemma mk2_add (x₁ y₁ x₂ y₂ : ℝ) :
    mk2 (x₁ + x₂) (y₁ + y₂) = mk2 x₁ y₁ + mk2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

private lemma mk2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mk2 (x₁ - x₂) (y₁ - y₂) = mk2 x₁ y₁ - mk2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

private lemma mk2_neg (x y : ℝ) : mk2 (-x) (-y) = -mk2 x y := by
  ext i; fin_cases i <;> rfl

private lemma mk2_smul (c x y : ℝ) : mk2 (c * x) (c * y) = c • mk2 x y := by
  ext i; fin_cases i <;> rfl

private lemma mk2_zero_zero : mk2 0 0 = (0 : Plane) := by
  ext i; fin_cases i <;> rfl

private lemma inner_eq (p q : Plane) :
    ⟪p, q⟫ = p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [mul_comm]

private lemma norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

private lemma norm_sq_mk2 (x y : ℝ) : ‖mk2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq]; rfl

private lemma inner_mk2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mk2 x₁ y₁, mk2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq]; rfl

private lemma continuous_ofLp (i : Fin 2) : Continuous (fun p : Plane => p.ofLp i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma continuous_mk2 : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma toLinearMap_trans (e₁ e₂ : Plane ≃ₗ[ℝ] Plane) :
    (e₁.trans e₂).toLinearMap = e₂.toLinearMap.comp e₁.toLinearMap := rfl

/-- Unit vector `(cos θ, sin θ)` on the unit circle. -/
private noncomputable def uvec (θ : ℝ) : Plane := mk2 (cos θ) (sin θ)

private lemma continuous_uvec : Continuous uvec :=
  continuous_mk2.comp (continuous_cos.prodMk continuous_sin)

private lemma norm_uvec (θ : ℝ) : ‖uvec θ‖ = 1 := by
  have h : ‖uvec θ‖ ^ 2 = 1 := by rw [uvec, norm_sq_mk2, cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (uvec θ)]

private lemma inner_uvec (α β : ℝ) : ⟪uvec α, uvec β⟫ = cos (α - β) := by
  rw [uvec, uvec, inner_mk2, cos_sub]

private lemma uvec_add_two_pi (θ : ℝ) : uvec (θ + 2 * π) = uvec θ := by
  simp [uvec, cos_add_two_pi, sin_add_two_pi]

private lemma uvec_add_int_two_pi (θ : ℝ) (k : ℤ) : uvec (θ + k * (2 * π)) = uvec θ := by
  simp [uvec, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

private lemma uvec_add_pi (θ : ℝ) : uvec (θ + π) = -uvec θ := by
  rw [uvec, uvec, cos_add_pi, sin_add_pi, mk2_neg]

private lemma uvec_sub_norm_sq (α β : ℝ) :
    ‖uvec α - uvec β‖ ^ 2 = 4 * sin ((α - β) / 2) ^ 2 := by
  rw [norm_sub_sq_real, norm_uvec, norm_uvec, inner_uvec]
  have h : α - β = 2 * ((α - β) / 2) := by ring
  conv_lhs => rw [h, cos_two_mul']
  have := cos_sq_add_sin_sq ((α - β) / 2)
  linarith

private lemma abs_sin_le_abs' (x : ℝ) : |sin x| ≤ |x| := by
  have hpos : ∀ y : ℝ, 0 ≤ y → |sin y| ≤ y := fun y hy => by
    rcases le_or_gt y 1 with h1 | h1
    · have hb := abs_le.mp (sin_bound (show |y| ≤ 1 by rwa [abs_of_nonneg hy]))
      rw [abs_of_nonneg hy] at hb
      have hnn : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [two_le_pi])
      rw [abs_of_nonneg hnn]
      have hy3 : 0 ≤ y ^ 3 * (1 / 6 - y ^ 2 / 100) :=
        mul_nonneg (pow_nonneg hy 3) (by nlinarith)
      linarith
    · exact le_trans (abs_sin_le_one y) (le_of_lt h1)
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hpos x hx
  · have hnx : 0 ≤ -x := by linarith
    simpa [abs_of_nonpos hx, sin_neg, abs_neg] using hpos (-x) hnx

private lemma norm_uvec_sub_le (α β : ℝ) : ‖uvec α - uvec β‖ ≤ |α - β| := by
  have hsq : ‖uvec α - uvec β‖ ^ 2 ≤ |α - β| ^ 2 := by
    rw [uvec_sub_norm_sq, sq_abs]
    have hs : |sin ((α - β) / 2)| ≤ |(α - β) / 2| := abs_sin_le_abs' _
    have hs2 : sin ((α - β) / 2) ^ 2 ≤ ((α - β) / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs ((α - β) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith
  nlinarith [norm_nonneg (uvec α - uvec β), abs_nonneg (α - β)]

/-- Linear map `Plane →ₗ[ℝ] Plane` from a `2 × 2` matrix. -/
private noncomputable def matLin (M : Matrix (Fin 2) (Fin 2) ℝ) : Plane →ₗ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    (M.toLin'.comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)

private lemma matLin_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) :
    matLin M p = mk2 (M 0 0 * p.ofLp 0 + M 0 1 * p.ofLp 1)
      (M 1 0 * p.ofLp 0 + M 1 1 * p.ofLp 1) := by
  ext i; fin_cases i <;> simp [matLin]

private lemma matLin_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (matLin M).det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  have h : (matLin M).det = M.toLin'.det :=
    LinearMap.det_conj M.toLin' (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  rw [h, LinearMap.det_toLin', Matrix.det_fin_two]

private noncomputable def matEquiv (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M.det ≠ 0) :
    Plane ≃ₗ[ℝ] Plane :=
  let d := M.det
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![M 1 1 / d, -M 0 1 / d], ![-M 1 0 / d, M 0 0 / d]]
  have h0 : ∀ x y : ℝ, (mk2 x y).ofLp 0 = x := fun _ _ => rfl
  have h1 : ∀ x y : ℝ, (mk2 x y).ofLp 1 = y := fun _ _ => rfl
  have hd : d = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have hdi : d * d⁻¹ = 1 := mul_inv_cancel₀ h
  LinearEquiv.ofLinearMap (matLin M) (matLin Minv)
    (by
      ext p : 1
      rw [LinearMap.comp_apply, LinearMap.id_apply, matLin_apply, matLin_apply, mk2_zero, mk2_one]
      conv_rhs => rw [← mk2_eta p]
      refine congrArg₂ mk2 ?_ ?_
      · simp only [Minv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
        calc M 0 0 * (M 1 1 * d⁻¹ * p.ofLp 0 + -M 0 1 * d⁻¹ * p.ofLp 1) +
              M 0 1 * (-M 1 0 * d⁻¹ * p.ofLp 0 + M 0 0 * d⁻¹ * p.ofLp 1)
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * d⁻¹ * p.ofLp 0 := by ring
          _ = p.ofLp 0 := by rw [← hd, hdi, one_mul]
      · simp only [Minv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
        calc M 1 0 * (M 1 1 * d⁻¹ * p.ofLp 0 + -M 0 1 * d⁻¹ * p.ofLp 1) +
              M 1 1 * (-M 1 0 * d⁻¹ * p.ofLp 0 + M 0 0 * d⁻¹ * p.ofLp 1)
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * d⁻¹ * p.ofLp 1 := by ring
          _ = p.ofLp 1 := by rw [← hd, hdi, one_mul])
    (by
      ext p : 1
      rw [LinearMap.comp_apply, LinearMap.id_apply, matLin_apply, matLin_apply, mk2_zero, mk2_one]
      conv_rhs => rw [← mk2_eta p]
      refine congrArg₂ mk2 ?_ ?_
      · simp only [Minv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
        calc M 1 1 * d⁻¹ * (M 0 0 * p.ofLp 0 + M 0 1 * p.ofLp 1) +
              -M 0 1 * d⁻¹ * (M 1 0 * p.ofLp 0 + M 1 1 * p.ofLp 1)
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * d⁻¹ * p.ofLp 0 := by ring
          _ = p.ofLp 0 := by rw [← hd, hdi, one_mul]
      · simp only [Minv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
        calc -M 1 0 * d⁻¹ * (M 0 0 * p.ofLp 0 + M 0 1 * p.ofLp 1) +
              M 0 0 * d⁻¹ * (M 1 0 * p.ofLp 0 + M 1 1 * p.ofLp 1)
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * d⁻¹ * p.ofLp 1 := by ring
          _ = p.ofLp 1 := by rw [← hd, hdi, one_mul])

private lemma matEquiv_toLinearMap (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M.det ≠ 0) :
    (matEquiv M h).toLinearMap = matLin M := rfl

private noncomputable def linToMat (L : Plane →ₗ[ℝ] Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.comp
    (L.comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap))

private lemma matLin_linToMat (L : Plane →ₗ[ℝ] Plane) : matLin (linToMat L) = L := by
  ext p i
  simp [matLin, linToMat]

private noncomputable def linToEquiv (L : Plane →ₗ[ℝ] Plane) (h : L.det ≠ 0) :
    Plane ≃ₗ[ℝ] Plane :=
  matEquiv (linToMat L) (by
    rw [Matrix.det_fin_two, ← matLin_det, matLin_linToMat]; exact h)

private lemma linToEquiv_apply (L : Plane →ₗ[ℝ] Plane) (h : L.det ≠ 0) (p : Plane) :
    linToEquiv L h p = L p := by
  change (linToEquiv L h).toLinearMap p = L p
  rw [linToEquiv, matEquiv_toLinearMap, matLin_linToMat]

/-- Planar rotation by angle `θ` as a linear equivalence. -/
private noncomputable def rotEquiv (θ : ℝ) : Plane ≃ₗ[ℝ] Plane :=
  matEquiv (Matrix.of ![![cos θ, -sin θ], ![sin θ, cos θ]]) (by
    rw [Matrix.det_fin_two]
    have := cos_sq_add_sin_sq θ
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith)

private lemma rotEquiv_apply (θ : ℝ) (p : Plane) :
    rotEquiv θ p = mk2 (cos θ * p.ofLp 0 - sin θ * p.ofLp 1)
      (sin θ * p.ofLp 0 + cos θ * p.ofLp 1) := by
  change (rotEquiv θ).toLinearMap p = _
  rw [rotEquiv, matEquiv_toLinearMap, matLin_apply]
  simp [sub_eq_add_neg]

private lemma rotEquiv_symm (θ : ℝ) : (rotEquiv θ).symm = rotEquiv (-θ) := by
  apply LinearEquiv.toLinearMap_injective
  ext p i
  have h : rotEquiv θ (rotEquiv (-θ) p) = p := by
    rw [rotEquiv_apply, rotEquiv_apply, cos_neg, sin_neg]
    have hcs := cos_sq_add_sin_sq θ
    conv_rhs => rw [← mk2_eta p]
    have h0 : cos θ * (cos θ * p.ofLp 0 - -sin θ * p.ofLp 1) -
        sin θ * (-sin θ * p.ofLp 0 + cos θ * p.ofLp 1) = p.ofLp 0 := by
      calc cos θ * (cos θ * p.ofLp 0 - -sin θ * p.ofLp 1) -
            sin θ * (-sin θ * p.ofLp 0 + cos θ * p.ofLp 1)
          = (cos θ ^ 2 + sin θ ^ 2) * p.ofLp 0 := by ring
        _ = p.ofLp 0 := by rw [hcs, one_mul]
    have h1 : sin θ * (cos θ * p.ofLp 0 - -sin θ * p.ofLp 1) +
        cos θ * (-sin θ * p.ofLp 0 + cos θ * p.ofLp 1) = p.ofLp 1 := by
      calc sin θ * (cos θ * p.ofLp 0 - -sin θ * p.ofLp 1) +
            cos θ * (-sin θ * p.ofLp 0 + cos θ * p.ofLp 1)
          = (cos θ ^ 2 + sin θ ^ 2) * p.ofLp 1 := by ring
        _ = p.ofLp 1 := by rw [hcs, one_mul]
    exact congrArg₂ mk2 h0 h1
  exact congrArg (fun q : Plane => q.ofLp i) ((rotEquiv θ).symm_apply_eq.mpr h.symm)

private lemma norm_rotEquiv (θ : ℝ) (p : Plane) : ‖rotEquiv θ p‖ = ‖p‖ := by
  have hsq : ‖rotEquiv θ p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [rotEquiv_apply, norm_sq_mk2, norm_sq_eq]
    have := cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [norm_nonneg (rotEquiv θ p), norm_nonneg p]

private lemma inner_rotEquiv (θ : ℝ) (p q : Plane) :
    ⟪rotEquiv θ p, rotEquiv θ q⟫ = ⟪p, q⟫ := by
  rw [rotEquiv_apply, rotEquiv_apply, inner_mk2, inner_eq]
  calc (cos θ * p.ofLp 0 - sin θ * p.ofLp 1) * (cos θ * q.ofLp 0 - sin θ * q.ofLp 1) +
        (sin θ * p.ofLp 0 + cos θ * p.ofLp 1) * (sin θ * q.ofLp 0 + cos θ * q.ofLp 1)
      = (cos θ ^ 2 + sin θ ^ 2) * (p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1) := by ring
    _ = p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 := by rw [cos_sq_add_sin_sq, one_mul]

private lemma rotEquiv_uvec (α β : ℝ) : rotEquiv α (uvec β) = uvec (α + β) := by
  rw [rotEquiv_apply, uvec, uvec, cos_add, sin_add]; rfl

private lemma rotEquiv_det (θ : ℝ) : (rotEquiv θ).toLinearMap.det = 1 := by
  rw [rotEquiv, matEquiv_toLinearMap, matLin_det]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := cos_sq_add_sin_sq θ
  linarith

private lemma rotEquiv_ball (θ : ℝ) :
    rotEquiv θ '' closedBall (0 : Plane) 1 = closedBall (0 : Plane) 1 := by
  ext p
  simp only [mem_image, mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨q, hq, hp⟩ => by rw [← hp, norm_rotEquiv]; exact hq,
    fun hp => ⟨rotEquiv (-θ) p, by rwa [norm_rotEquiv], ?_⟩⟩
  rw [← rotEquiv_symm, LinearEquiv.apply_symm_apply]

/-- Every unit vector is `uvec θ` for some `θ` in any given half-open interval of length `2π`. -/
private lemma exists_uvec_eq (p : Plane) (hp : ‖p‖ = 1) (base : ℝ) :
    ∃ θ ∈ Ico base (base + 2 * π), uvec θ = p := by
  have hcs : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = 1 := by rw [← norm_sq_eq, hp, one_pow]
  let z : ℂ := ⟨p.ofLp 0, p.ofLp 1⟩
  have hz : z ≠ 0 := by
    intro h0
    have hx : p.ofLp 0 = 0 := congrArg Complex.re h0
    have hy : p.ofLp 1 = 0 := congrArg Complex.im h0
    nlinarith
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : p.ofLp 0 * p.ofLp 0 + p.ofLp 1 * p.ofLp 1 = 1 := by nlinarith
    rw [this, sqrt_one]
  let θ₀ : ℝ := z.arg
  have hu₀ : uvec θ₀ = p := by
    have hc : cos θ₀ = p.ofLp 0 := by rw [Complex.cos_arg hz, hnorm, div_one]
    have hs : sin θ₀ = p.ofLp 1 := by rw [Complex.sin_arg, hnorm, div_one]
    rw [uvec, hc, hs, mk2_eta]
  let k : ℤ := ⌊(θ₀ - base) / (2 * π)⌋
  refine ⟨θ₀ - k * (2 * π), ⟨?_, ?_⟩, ?_⟩
  · have hk := Int.floor_le ((θ₀ - base) / (2 * π))
    rw [le_div_iff₀ (by positivity)] at hk
    linarith
  · have hk := Int.lt_floor_add_one ((θ₀ - base) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  · have h := uvec_add_int_two_pi θ₀ (-k)
    push_cast at h
    simpa [sub_eq_add_neg] using h.trans hu₀

private lemma exists_polar_near {q : Plane} {θ₀ δ : ℝ} (hq : q ≠ 0)
    (hδ0 : 0 < δ) (hδpi : δ ≤ π)
    (hclose : ‖(‖q‖⁻¹ • q) - uvec θ₀‖ < 2 * sin (δ / 2)) :
    ∃ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), q = ‖q‖ • uvec θ := by
  have hnorm : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq (‖q‖⁻¹ • q) hnorm (θ₀ - π)
  have hdist : 2 * |sin ((θ - θ₀) / 2)| < 2 * sin (δ / 2) := by
    have hsq := uvec_sub_norm_sq θ θ₀
    have h1 : ‖uvec θ - uvec θ₀‖ = 2 * |sin ((θ - θ₀) / 2)| := by
      have hnn : 0 ≤ 2 * |sin ((θ - θ₀) / 2)| := by positivity
      have : ‖uvec θ - uvec θ₀‖ ^ 2 = (2 * |sin ((θ - θ₀) / 2)|) ^ 2 := by
        rw [hsq]; ring_nf; rw [sq_abs]
      nlinarith [norm_nonneg (uvec θ - uvec θ₀)]
    rwa [← h1, hθ]
  have habs_le : |(θ - θ₀) / 2| ≤ π / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hlt : |(θ - θ₀) / 2| < δ / 2 := by
    by_contra hge
    push Not at hge
    have hsin_le : sin (δ / 2) ≤ sin |(θ - θ₀) / 2| :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) habs_le hge
    have hsin_abs : sin |(θ - θ₀) / 2| = |sin ((θ - θ₀) / 2)| := by
      rcases le_total 0 ((θ - θ₀) / 2) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
      · rw [abs_of_nonpos h0, sin_neg, abs_of_nonpos
          (sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith))]
    linarith
  rw [abs_lt] at hlt
  refine ⟨θ, ⟨by linarith, by linarith⟩, ?_⟩
  rw [hθ, smul_inv_smul₀ (norm_ne_zero_iff.mpr hq)]

/-! ### Section 2: Lagrange trigonometric alternation obstructions -/

/-- Sum of leading-term Lagrange weights of a polynomial of degree `< m` over `m` distinct nodes
is zero. -/
private lemma lagrange_sum_eq_zero {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℂ)
    (hinj : Function.Injective z) (P : Polynomial ℂ) (hdeg : P.natDegree + 2 ≤ m) :
    ∑ j : Fin m, P.eval (z j) / ∏ k ∈ Finset.univ.erase j, (z j - z k) = 0 := by
  open Polynomial in
  let c : Fin m → ℂ := fun j => P.eval (z j) / ∏ k ∈ Finset.univ.erase j, (z j - z k)
  let L : Fin m → Polynomial ℂ := fun j => ∏ k ∈ Finset.univ.erase j, (X - C (z k))
  let Q : Polynomial ℂ := ∑ j : Fin m, C (c j) * L j
  have hprod_ne : ∀ j : Fin m, ∏ k ∈ Finset.univ.erase j, (z j - z k) ≠ 0 := by
    intro j
    refine Finset.prod_ne_zero_iff.mpr (fun k hk => sub_ne_zero.mpr ?_)
    exact fun h => (Finset.ne_of_mem_erase hk) (hinj h.symm)
  have hL_deg : ∀ j : Fin m, (L j).natDegree = m - 1 := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
    simp [Finset.card_erase_of_mem]
  have hL_lead : ∀ j : Fin m, (L j).coeff (m - 1) = 1 := by
    intro j
    have hmon : (L j).Monic := Polynomial.monic_prod_of_monic _ _
      (fun k _ => Polynomial.monic_X_sub_C _)
    rw [← hL_deg j]; exact hmon.leadingCoeff
  have hQ_eval : ∀ i : Fin m, Q.eval (z i) = P.eval (z i) := by
    intro i
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single i]
    · have hLi : (L i).eval (z i) = ∏ k ∈ Finset.univ.erase i, (z i - z k) := by
        simp [L, Polynomial.eval_prod]
      rw [hLi]
      exact div_mul_cancel₀ _ (hprod_ne i)
    · intro j _ hji
      have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have h0 : (L j).eval (z i) = 0 := by
        simp only [L, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hQP : Q = P := by
    by_contra hne
    have hsub : Q - P ≠ 0 := sub_ne_zero.mpr hne
    have hQ_le : Q.natDegree ≤ m - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [hL_deg j]
    have hsub_le : (Q - P).natDegree ≤ m - 1 :=
      (Polynomial.natDegree_sub_le Q P).trans (max_le hQ_le (by omega))
    have hroots : Finset.image z Finset.univ ⊆ (Q - P).roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
        Polynomial.eval_sub, hQ_eval i, sub_self]
    have hcard : m ≤ (Q - P).roots.card := by
      calc m = (Finset.image z Finset.univ).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ (Q - P).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ (Q - P).roots.card := Multiset.toFinset_card_le _
    have hbound := Polynomial.card_roots' (Q - P)
    omega
  have hPcoeff : P.coeff (m - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← hQP] at hPcoeff
  simpa [Q, Polynomial.finsetSum_coeff, hL_lead] using hPcoeff

private lemma exp_sub_eq_sin (a b : ℝ) :
    Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      2 * Complex.I * (sin ((a - b) / 2) : ℂ) *
        Complex.exp (Complex.I * ((a + b) / 2)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  set u : ℂ := ((a - b) / 2 : ℝ) * Complex.I
  set v : ℂ := Complex.I * (((a : ℂ) + (b : ℂ)) / 2)
  have hu : -(((a - b) / 2 : ℝ) : ℂ) * Complex.I = -u := by simp [u]
  rw [hu]
  have e1 : Complex.exp u * Complex.exp v = Complex.exp (Complex.I * a) := by
    rw [← Complex.exp_add]; congr 1; simp only [u, v]; push_cast; ring
  have e2 : Complex.exp (-u) * Complex.exp v = Complex.exp (Complex.I * b) := by
    rw [← Complex.exp_add]; congr 1; simp only [u, v]; push_cast; ring
  have hmid : Complex.exp u - Complex.exp (-u) =
      2 * Complex.I * ((Complex.exp (-u) - Complex.exp u) * Complex.I / 2) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.exp u - Complex.exp (-u)
        = (Complex.exp (-u) - Complex.exp u) * (-1) := by ring
      _ = (Complex.exp (-u) - Complex.exp u) * (Complex.I * Complex.I) := by rw [hI]
      _ = 2 * Complex.I * ((Complex.exp (-u) - Complex.exp u) * Complex.I / 2) := by ring
  rw [← e1, ← e2, ← sub_mul, hmid]

/-- Unified `2d + 2`-node trigonometric alternation identity on the circle. -/
private lemma trig_alternation_sum {d : ℕ} (t : Fin (2 * d + 2) → ℝ)
    (hmono : StrictMono t) (hwrap : t ⟨2 * d + 1, by omega⟩ < t ⟨0, by omega⟩ + 2 * π)
    (h : ℝ → ℝ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ 2 * d)
    (heval : ∀ j : Fin (2 * d + 2),
      P.eval (Complex.exp (Complex.I * t j)) =
        Complex.exp (Complex.I * t j) ^ d * (h (t j) : ℂ)) :
    ∑ j : Fin (2 * d + 2),
      h (t j) / ∏ k ∈ Finset.univ.erase j, sin ((t j - t k) / 2) = 0 := by
  let m := 2 * d + 2
  let z : Fin m → ℂ := fun j => Complex.exp (Complex.I * t j)
  have hdiff_bound : ∀ j k : Fin m, j ≠ k →
      0 < |(t j - t k) / 2| ∧ |(t j - t k) / 2| < π := by
    intro j k hjk
    have hj0 : t ⟨0, by omega⟩ ≤ t j :=
      if h0 : (⟨0, by omega⟩ : Fin m) = j then by rw [h0]
      else le_of_lt (hmono (Fin.pos_iff_ne_zero.mpr (Ne.symm h0)))
    have hj1 : t j ≤ t ⟨2 * d + 1, by omega⟩ :=
      if h1 : j.val = 2 * d + 1 then by rw [show j = ⟨2 * d + 1, by omega⟩ from Fin.ext h1]
      else le_of_lt (hmono (Fin.lt_def.mpr (by have := j.isLt; change j.val < 2 * d + 1; omega)))
    have hk0 : t ⟨0, by omega⟩ ≤ t k :=
      if h0 : (⟨0, by omega⟩ : Fin m) = k then by rw [h0]
      else le_of_lt (hmono (Fin.pos_iff_ne_zero.mpr (Ne.symm h0)))
    have hk1 : t k ≤ t ⟨2 * d + 1, by omega⟩ :=
      if h1 : k.val = 2 * d + 1 then by rw [show k = ⟨2 * d + 1, by omega⟩ from Fin.ext h1]
      else le_of_lt (hmono (Fin.lt_def.mpr (by have := k.isLt; change k.val < 2 * d + 1; omega)))
    have hne : t j ≠ t k := hmono.injective.ne hjk
    refine ⟨by positivity, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  have hsin_ne : ∀ j k : Fin m, j ≠ k → sin ((t j - t k) / 2) ≠ 0 := by
    intro j k hjk
    rcases hdiff_bound j k hjk with ⟨h0, hpi⟩
    rcases lt_or_gt_of_ne (hmono.injective.ne hjk) with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hpi
      exact ne_of_lt (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
    · rw [abs_of_pos (by linarith)] at hpi
      exact ne_of_gt (sin_pos_of_pos_of_lt_pi (by linarith) hpi)
  have hinj : Function.Injective z := by
    intro j k hjk
    by_contra hne
    have h0 : z j - z k = 0 := sub_eq_zero.mpr hjk
    rw [exp_sub_eq_sin] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) h0
      · exact hsin_ne j k hne (Complex.ofReal_eq_zero.mp h0)
    · exact Complex.exp_ne_zero _ h0
  have hsum := lagrange_sum_eq_zero (m := m) (by omega) z hinj P (by omega)
  let S : ℝ := ∑ l : Fin m, t l
  let C₀ : ℂ := ((2 * Complex.I) ^ (2 * d + 1) * Complex.exp (Complex.I * (S / 2)))⁻¹
  have hC₀ : C₀ ≠ 0 := inv_ne_zero (mul_ne_zero
    (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)) (Complex.exp_ne_zero _))
  have hterm : ∀ j : Fin m,
      P.eval (z j) / ∏ k ∈ Finset.univ.erase j, (z j - z k) =
        C₀ * ((h (t j) / ∏ k ∈ Finset.univ.erase j, sin ((t j - t k) / 2) : ℝ) : ℂ) := by
    intro j
    have hcard : (Finset.univ.erase j).card = 2 * d + 1 := by
      simp [Finset.card_erase_of_mem, m]
    have hden : ∏ k ∈ Finset.univ.erase j, (z j - z k) =
        (2 * Complex.I) ^ (2 * d + 1) *
          (∏ k ∈ Finset.univ.erase j, (sin ((t j - t k) / 2) : ℂ)) *
          (z j ^ d * Complex.exp (Complex.I * (S / 2))) := by
      conv_lhs => arg 2; ext k; rw [exp_sub_eq_sin]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard,
        ← Complex.exp_sum]
      congr 1
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hsum_er : ∑ k ∈ Finset.univ.erase j, (t j + t k) / 2 = (d : ℝ) * t j + S / 2 := by
        have h1 : ∑ k ∈ Finset.univ.erase j, (t j + t k) / 2 =
            ∑ k ∈ Finset.univ.erase j, (t j / 2 + t k / 2) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
          ← Finset.sum_div]
        have h2 : ∑ k ∈ Finset.univ.erase j, t k = S - t j :=
          eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ t (Finset.mem_univ j))
        rw [h2]; push_cast; ring
      calc ∑ x ∈ Finset.univ.erase j, Complex.I * (((t j : ℂ) + (t x : ℂ)) / 2)
          = Complex.I * ((∑ x ∈ Finset.univ.erase j, (t j + t x) / 2 : ℝ) : ℂ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ = (d : ℂ) * (Complex.I * (t j : ℂ)) + Complex.I * ((S : ℂ) / 2) := by
            rw [hsum_er]; push_cast; ring
    rw [heval j, hden]
    have hzd : z j ^ d ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have h2I : (2 * Complex.I) ^ (2 * d + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hexp : Complex.exp (Complex.I * (S / 2)) ≠ 0 := Complex.exp_ne_zero _
    simp only [C₀, Complex.ofReal_div, Complex.ofReal_prod]
    change z j ^ d * (h (t j) : ℂ) / _ = _
    field_simp [hzd, h2I, hexp]
  have hsum' : C₀ * ((∑ j : Fin m,
      h (t j) / ∏ k ∈ Finset.univ.erase j, sin ((t j - t k) / 2) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    simpa only [hterm] using hsum
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsum').resolve_left hC₀)

private lemma denom_sign_of_cyclic {d : ℕ} (t : Fin (2 * d + 2) → ℝ)
    (hmono : StrictMono t) (hwrap : t ⟨2 * d + 1, by omega⟩ < t ⟨0, by omega⟩ + 2 * π)
    (j : Fin (2 * d + 2)) :
    (Even j.val → ∏ k ∈ Finset.univ.erase j, sin ((t j - t k) / 2) < 0) ∧
    (Odd j.val → 0 < ∏ k ∈ Finset.univ.erase j, sin ((t j - t k) / 2)) := by
  let m := 2 * d + 2
  have hsplit : Finset.univ.erase j =
      (Finset.univ.filter (fun k : Fin m => k < j)) ∪
      (Finset.univ.filter (fun k : Fin m => j < k)) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin m => k < j))
      (Finset.univ.filter (fun k : Fin m => j < k)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
  have hbounds : ∀ a : Fin m, t ⟨0, by omega⟩ ≤ t a ∧ t a ≤ t ⟨2 * d + 1, by omega⟩ := by
    intro a
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.zero_le a.val) with h0 | h0
      · exact le_of_eq (congrArg t (Fin.ext h0))
      · exact le_of_lt (hmono (Fin.lt_def.mpr h0))
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ a.isLt) with h1 | h1
      · exact le_of_eq (congrArg t (Fin.ext h1))
      · exact le_of_lt (hmono (Fin.lt_def.mpr h1))
  have hpos_low : 0 < ∏ k ∈ Finset.univ.filter (fun k : Fin m => k < j),
      sin ((t j - t k) / 2) := by
    refine Finset.prod_pos (fun k hk => ?_)
    have hkj : t k < t j := hmono (Finset.mem_filter.mp hk).2
    have := hbounds j; have := hbounds k
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hneg_each : ∀ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
      sin ((t j - t k) / 2) < 0 := by
    intro k hk
    have hjk : t j < t k := hmono (Finset.mem_filter.mp hk).2
    have := hbounds j; have := hbounds k
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  let U := Finset.univ.filter (fun k : Fin m => j < k)
  have hU_card : U.card = 2 * d + 1 - j.val := by
    have : U = Finset.Ioi j := by ext k; simp [U]
    rw [this, Fin.card_Ioi]; omega
  have hprod_abs : ∏ k ∈ U, sin ((t j - t k) / 2) =
      (-1 : ℝ) ^ U.card * ∏ k ∈ U, (-sin ((t j - t k) / 2)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => by ring)
  have hU_pos : 0 < ∏ k ∈ U, (-sin ((t j - t k) / 2)) :=
    Finset.prod_pos (fun k hk => neg_pos.mpr (hneg_each k hk))
  rw [hsplit, Finset.prod_union hdisj]
  change (Even j.val → _ * (∏ k ∈ U, _) < 0) ∧ (Odd j.val → 0 < _ * (∏ k ∈ U, _))
  rw [hprod_abs]
  have hjle : j.val ≤ 2 * d + 1 := Nat.le_of_lt_succ j.isLt
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rcases he with ⟨r, hr⟩
    have hodd : Odd U.card := ⟨d - r, by omega⟩
    rw [hodd.neg_one_pow]
    nlinarith
  · rcases ho with ⟨r, hr⟩
    have heven : Even U.card := ⟨d - r, by omega⟩
    rw [heven.neg_one_pow]
    nlinarith

private lemma trig_poly_d1 (A₀ A₁ B₁ : ℝ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2 ∧ ∀ θ : ℝ,
      P.eval (Complex.exp (Complex.I * θ)) =
        Complex.exp (Complex.I * θ) ^ 1 * ((A₀ + A₁ * cos θ + B₁ * sin θ : ℝ) : ℂ) := by
  open Polynomial in
  let c0 : ℂ := (A₁ / 2 : ℂ) + (B₁ / 2 : ℂ) * Complex.I
  let c1 : ℂ := (A₀ : ℂ)
  let c2 : ℂ := (A₁ / 2 : ℂ) - (B₁ / 2 : ℂ) * Complex.I
  refine ⟨C c0 + C c1 * X + C c2 * X ^ 2, ?_, fun θ => ?_⟩
  · compute_degree!
  · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, pow_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.cos, Complex.sin, c0, c1, c2]
    have hinv : Complex.exp (Complex.I * ↑θ) * Complex.exp (-↑θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (θ : ℂ) + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hcomm : Complex.exp (↑θ * Complex.I) = Complex.exp (Complex.I * ↑θ) := by
      rw [mul_comm]
    rw [hcomm]
    linear_combination (-(A₁ : ℂ) / 2 - (B₁ : ℂ) / 2 * Complex.I) * hinv

private lemma trig_poly_d2 (A₀ A₁ B₁ A₂ B₂ : ℝ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 ∧ ∀ θ : ℝ,
      P.eval (Complex.exp (Complex.I * θ)) =
        Complex.exp (Complex.I * θ) ^ 2 *
          ((A₀ + A₁ * cos θ + B₁ * sin θ + A₂ * cos (2 * θ) + B₂ * sin (2 * θ) : ℝ) : ℂ) := by
  open Polynomial in
  let c0 : ℂ := (A₂ / 2 : ℂ) + (B₂ / 2 : ℂ) * Complex.I
  let c1 : ℂ := (A₁ / 2 : ℂ) + (B₁ / 2 : ℂ) * Complex.I
  let c2 : ℂ := (A₀ : ℂ)
  let c3 : ℂ := (A₁ / 2 : ℂ) - (B₁ / 2 : ℂ) * Complex.I
  let c4 : ℂ := (A₂ / 2 : ℂ) - (B₂ / 2 : ℂ) * Complex.I
  refine ⟨C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4, ?_, fun θ => ?_⟩
  · compute_degree!
  · set w : ℂ := Complex.exp (Complex.I * ↑θ)
    set wi : ℂ := Complex.exp (-(Complex.I * ↑θ))
    have hinv : w * wi = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hinv2 : w ^ 2 * wi ^ 2 = 1 := by
      calc w ^ 2 * wi ^ 2 = (w * wi) ^ 2 := by ring
        _ = 1 := by rw [hinv, one_pow]
    have hcos1 : (cos θ : ℂ) = (w + wi) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1; congr 1
      · simp [w, mul_comm]
      · simp [wi, mul_comm]
    have hsin1 : (sin θ : ℂ) = (wi - w) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
      congr 1; congr 1; congr 1
      · simp [wi, mul_comm]
      · simp [w, mul_comm]
    have hw2 : Complex.exp (↑(2 * θ) * Complex.I) = w ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hwi2 : Complex.exp (-↑(2 * θ) * Complex.I) = wi ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hcos2 : (cos (2 * θ) : ℂ) = (w ^ 2 + wi ^ 2) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, hw2, hwi2]
    have hsin2 : (sin (2 * θ) : ℂ) = (wi ^ 2 - w ^ 2) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin, hw2, hwi2]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X,
      Complex.ofReal_add, Complex.ofReal_mul, hcos1, hsin1, hcos2, hsin2, c0, c1, c2, c3, c4]
    linear_combination
      (-(A₂ : ℂ) / 2 - (B₂ : ℂ) / 2 * Complex.I) * hinv2 +
      (-(A₁ : ℂ) / 2 - (B₁ : ℂ) / 2 * Complex.I) * w * hinv

private lemma no_six_alt (A₀ A₁ B₁ A₂ B₂ : ℝ) (t : Fin 6 → ℝ)
    (hmono : StrictMono t) (hwrap : t 5 < t 0 + 2 * π)
    (h0 : 0 ≤ A₀ + A₁ * cos (t 0) + B₁ * sin (t 0) + A₂ * cos (2 * t 0) + B₂ * sin (2 * t 0))
    (h1 : A₀ + A₁ * cos (t 1) + B₁ * sin (t 1) + A₂ * cos (2 * t 1) + B₂ * sin (2 * t 1) ≤ 0)
    (h2 : 0 ≤ A₀ + A₁ * cos (t 2) + B₁ * sin (t 2) + A₂ * cos (2 * t 2) + B₂ * sin (2 * t 2))
    (h3 : A₀ + A₁ * cos (t 3) + B₁ * sin (t 3) + A₂ * cos (2 * t 3) + B₂ * sin (2 * t 3) ≤ 0)
    (h4 : 0 ≤ A₀ + A₁ * cos (t 4) + B₁ * sin (t 4) + A₂ * cos (2 * t 4) + B₂ * sin (2 * t 4))
    (h5 : A₀ + A₁ * cos (t 5) + B₁ * sin (t 5) + A₂ * cos (2 * t 5) + B₂ * sin (2 * t 5) < 0) :
    False := by
  let h : ℝ → ℝ := fun θ => A₀ + A₁ * cos θ + B₁ * sin θ + A₂ * cos (2 * θ) + B₂ * sin (2 * θ)
  obtain ⟨P, hdeg, heval⟩ := trig_poly_d2 A₀ A₁ B₁ A₂ B₂
  have hsum := trig_alternation_sum (d := 2) t hmono hwrap h P hdeg (fun j => heval (t j))
  have s0 := (denom_sign_of_cyclic (d := 2) t hmono hwrap 0).1 ⟨0, rfl⟩
  have s1 := (denom_sign_of_cyclic (d := 2) t hmono hwrap 1).2 ⟨0, rfl⟩
  have s2 := (denom_sign_of_cyclic (d := 2) t hmono hwrap 2).1 ⟨1, rfl⟩
  have s3 := (denom_sign_of_cyclic (d := 2) t hmono hwrap 3).2 ⟨1, rfl⟩
  have s4 := (denom_sign_of_cyclic (d := 2) t hmono hwrap 4).1 ⟨2, rfl⟩
  have s5 := (denom_sign_of_cyclic (d := 2) t hmono hwrap 5).2 ⟨2, rfl⟩
  have q0 : h (t 0) / ∏ k ∈ Finset.univ.erase (0 : Fin 6), sin ((t 0 - t k) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos h0 (le_of_lt s0)
  have q1 : h (t 1) / ∏ k ∈ Finset.univ.erase (1 : Fin 6), sin ((t 1 - t k) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h1 (le_of_lt s1)
  have q2 : h (t 2) / ∏ k ∈ Finset.univ.erase (2 : Fin 6), sin ((t 2 - t k) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos h2 (le_of_lt s2)
  have q3 : h (t 3) / ∏ k ∈ Finset.univ.erase (3 : Fin 6), sin ((t 3 - t k) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h3 (le_of_lt s3)
  have q4 : h (t 4) / ∏ k ∈ Finset.univ.erase (4 : Fin 6), sin ((t 4 - t k) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos h4 (le_of_lt s4)
  have q5 : h (t 5) / ∏ k ∈ Finset.univ.erase (5 : Fin 6), sin ((t 5 - t k) / 2) < 0 :=
    div_neg_of_neg_of_pos h5 s5
  rw [Fin.sum_univ_six] at hsum
  linarith

private lemma no_four_alt (A₀ A₁ B₁ : ℝ) (s : Fin 4 → ℝ)
    (hmono : StrictMono s) (hwrap : s 3 < s 0 + 2 * π)
    (h0 : 0 ≤ A₀ + A₁ * cos (s 0) + B₁ * sin (s 0))
    (h1 : A₀ + A₁ * cos (s 1) + B₁ * sin (s 1) ≤ 0)
    (h2 : 0 ≤ A₀ + A₁ * cos (s 2) + B₁ * sin (s 2))
    (h3 : A₀ + A₁ * cos (s 3) + B₁ * sin (s 3) < 0) : False := by
  let h : ℝ → ℝ := fun θ => A₀ + A₁ * cos θ + B₁ * sin θ
  obtain ⟨P, hdeg, heval⟩ := trig_poly_d1 A₀ A₁ B₁
  have hsum := trig_alternation_sum (d := 1) s hmono hwrap h P hdeg (fun j => heval (s j))
  have s0 := (denom_sign_of_cyclic (d := 1) s hmono hwrap 0).1 ⟨0, rfl⟩
  have s1 := (denom_sign_of_cyclic (d := 1) s hmono hwrap 1).2 ⟨0, rfl⟩
  have s2 := (denom_sign_of_cyclic (d := 1) s hmono hwrap 2).1 ⟨1, rfl⟩
  have s3 := (denom_sign_of_cyclic (d := 1) s hmono hwrap 3).2 ⟨1, rfl⟩
  have q0 : h (s 0) / ∏ k ∈ Finset.univ.erase (0 : Fin 4), sin ((s 0 - s k) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos h0 (le_of_lt s0)
  have q1 : h (s 1) / ∏ k ∈ Finset.univ.erase (1 : Fin 4), sin ((s 1 - s k) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h1 (le_of_lt s1)
  have q2 : h (s 2) / ∏ k ∈ Finset.univ.erase (2 : Fin 4), sin ((s 2 - s k) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos h2 (le_of_lt s2)
  have q3 : h (s 3) / ∏ k ∈ Finset.univ.erase (3 : Fin 4), sin ((s 3 - s k) / 2) < 0 :=
    div_neg_of_neg_of_pos h3 s3
  rw [Fin.sum_univ_four] at hsum
  linarith

private lemma strictMono_fin6 {a0 a1 a2 a3 a4 a5 : ℝ}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) (h45 : a4 < a5) :
    StrictMono (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma strictMono_fin4 {a0 a1 a2 a3 : ℝ}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) :
    StrictMono (![a0, a1, a2, a3] : Fin 4 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Six alternating interior/exterior points on the unit circle exclude any intermediate ellipse. -/
private lemma hasNoEllipseBetween_of_six {M L : Set Plane} (h0 : (0 : Plane) ∈ interior M)
    {φ₁ ψ₁ φ₂ ψ₂ φ₃ ψ₃ r₁ r₂ r₃ : ℝ}
    (h1 : φ₁ < ψ₁) (h2 : ψ₁ < φ₂) (h3 : φ₂ < ψ₂) (h4 : ψ₂ < φ₃)
    (h5 : φ₃ < ψ₃) (h6 : ψ₃ < φ₁ + 2 * π)
    (hL1 : uvec φ₁ ∉ interior L) (hL2 : uvec φ₂ ∉ interior L) (hL3 : uvec φ₃ ∉ interior L)
    (hr1 : 1 ≤ r₁) (hr2 : 1 ≤ r₂) (hr3 : 1 < r₃)
    (hM1 : r₁ • uvec ψ₁ ∈ M) (hM2 : r₂ • uvec ψ₂ ∈ M) (hM3 : r₃ • uvec ψ₃ ∈ M) :
    HasNoEllipseBetween M L := by
  rintro ⟨E, ⟨f, rfl⟩, hME, hEL⟩
  let g : Plane ≃ᵃ[ℝ] Plane := f.symm
  let P : Plane → ℝ := fun z => ‖g z‖ ^ 2 - 1
  have hmem : ∀ z : Plane, z ∈ f '' closedBall 0 1 ↔ P z ≤ 0 := by
    intro z
    simp only [mem_image, mem_closedBall, dist_zero_right, P, g]
    refine ⟨fun ⟨w, hw, hwz⟩ => ?_, fun hz => ⟨f.symm z, ?_, f.apply_symm_apply z⟩⟩
    · have : f.symm z = w := f.symm_apply_eq.mpr hwz.symm
      rw [this]; nlinarith [norm_nonneg w]
    · nlinarith [norm_nonneg (f.symm z)]
  have hP_out : ∀ z : Plane, z ∉ interior L → 0 ≤ P z := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hcont : Continuous P :=
      (continuous_norm.comp g.continuous_of_finiteDimensional).pow 2 |>.sub
      continuous_const
    have hopen : IsOpen {w : Plane | P w < 0} := isOpen_lt hcont continuous_const
    have hsub : {w : Plane | P w < 0} ⊆ L :=
      fun w hw => hEL ((hmem w).mpr (le_of_lt hw))
    exact hz (mem_interior.mpr ⟨{w | P w < 0}, hsub, hopen, hlt⟩)
  have hP0 : P 0 < 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have h0le : P 0 ≤ 0 := (hmem 0).mp (hME (hball (mem_ball_self hδ)))
    by_contra hge
    push Not at hge
    have hnorm0 : ‖g 0‖ = 1 := by
      have : ‖g 0‖ ^ 2 = 1 := by dsimp [P] at h0le hge; linarith
      nlinarith [norm_nonneg (g 0)]
    let w : Plane := g.linear.symm (g 0)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : g 0 = 0 := by simpa [w] using congrArg g.linear hw0
      rw [this, norm_zero] at hnorm0; norm_num at hnorm0
    let t : ℝ := δ / (2 * ‖w‖)
    have ht : 0 < t := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw_ne))
    have htw_mem : t • w ∈ ball (0 : Plane) δ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      simp only [t]
      have : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [norm_ne_zero_iff.mpr hw_ne]
      rw [this]; linarith
    have hgtw : g (t • w) = (1 + t) • g 0 := by
      have haff : g (t • w) = g.linear (t • w) +ᵥ g 0 := by
        simpa using g.map_vadd (0 : Plane) (t • w)
      rw [haff, LinearEquiv.map_smul, show g.linear w = g 0 from g.linear.apply_symm_apply _,
        vadd_eq_add, add_smul, one_smul, add_comm]
    have hle : P (t • w) ≤ 0 := (hmem _).mp (hME (hball htw_mem))
    dsimp [P] at hle
    rw [hgtw, norm_smul, hnorm0, mul_one, Real.norm_of_nonneg (by linarith)] at hle
    nlinarith
  have hP_conv : ∀ (z : Plane) {r : ℝ}, 1 ≤ r → P (r • z) ≤ 0 →
      P z ≤ (1 - r⁻¹) * P 0 := by
    intro z r hr hrz
    have hr0 : 0 < r := by linarith
    have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr (le_of_lt hr0)
    have hrinv1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have hgz : g z = r⁻¹ • g (r • z) + (1 - r⁻¹) • g 0 := by
      have h1 := g.map_vadd (0 : Plane) z
      have h2 := g.map_vadd (0 : Plane) (r • z)
      simp only [vadd_eq_add, add_zero] at h1 h2
      rw [h1, h2, LinearEquiv.map_smul, smul_add, inv_smul_smul₀ (ne_of_gt hr0),
        sub_smul, one_smul]
      abel
    have hn : ‖g z‖ ≤ r⁻¹ * ‖g (r • z)‖ + (1 - r⁻¹) * ‖g 0‖ := by
      calc ‖g z‖ ≤ ‖r⁻¹ • g (r • z)‖ + ‖(1 - r⁻¹) • g 0‖ := by rw [hgz]; exact norm_add_le _ _
        _ = r⁻¹ * ‖g (r • z)‖ + (1 - r⁻¹) * ‖g 0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hrinv0,
            Real.norm_of_nonneg (sub_nonneg.mpr hrinv1)]
    have hsq : ‖g z‖ ^ 2 ≤ r⁻¹ * ‖g (r • z)‖ ^ 2 + (1 - r⁻¹) * ‖g 0‖ ^ 2 := by
      have hdiff : r⁻¹ * ‖g (r • z)‖ ^ 2 + (1 - r⁻¹) * ‖g 0‖ ^ 2 -
          (r⁻¹ * ‖g (r • z)‖ + (1 - r⁻¹) * ‖g 0‖) ^ 2 =
          r⁻¹ * (1 - r⁻¹) * (‖g (r • z)‖ - ‖g 0‖) ^ 2 := by ring
      have hnn : 0 ≤ r⁻¹ * (1 - r⁻¹) * (‖g (r • z)‖ - ‖g 0‖) ^ 2 :=
        mul_nonneg (mul_nonneg hrinv0 (sub_nonneg.mpr hrinv1)) (sq_nonneg _)
      nlinarith [norm_nonneg (g z), norm_nonneg (g (r • z)), norm_nonneg (g 0)]
    dsimp [P] at hrz ⊢
    nlinarith
  -- Express P (uvec θ) as a degree-2 trigonometric polynomial
  let e1 : Plane := g.linear (mk2 1 0)
  let e2 : Plane := g.linear (mk2 0 1)
  let v0 : Plane := g 0
  let A₀ : ℝ := (‖e1‖ ^ 2 + ‖e2‖ ^ 2) / 2 + ‖v0‖ ^ 2 - 1
  let A₁ : ℝ := 2 * ⟪e1, v0⟫
  let B₁ : ℝ := 2 * ⟪e2, v0⟫
  let A₂ : ℝ := (‖e1‖ ^ 2 - ‖e2‖ ^ 2) / 2
  let B₂ : ℝ := ⟪e1, e2⟫
  have hP_trig : ∀ θ : ℝ, P (uvec θ) =
      A₀ + A₁ * cos θ + B₁ * sin θ + A₂ * cos (2 * θ) + B₂ * sin (2 * θ) := by
    intro θ
    have hgu : g (uvec θ) = cos θ • e1 + sin θ • e2 + v0 := by
      have hu : uvec θ = cos θ • mk2 1 0 + sin θ • mk2 0 1 := by
        ext i; fin_cases i <;> simp [uvec]
      have hm := g.map_vadd (0 : Plane) (uvec θ)
      simp only [vadd_eq_add, add_zero] at hm
      rw [hm, hu, map_add, map_smul, map_smul]
    dsimp [P, A₀, A₁, B₁, A₂, B₂]
    rw [hgu, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq e1,
      ← real_inner_self_eq_norm_sq e2, ← real_inner_self_eq_norm_sq v0]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v0, real_inner_comm e2 e1, cos_two_mul', sin_two_mul]
    have hcs := cos_sq_add_sin_sq θ
    linear_combination ((⟪e1, e1⟫ + ⟪e2, e2⟫) / 2) * hcs
  have hp1 : P (uvec ψ₁) ≤ 0 := by
    have := hP_conv (uvec ψ₁) hr1 ((hmem _).mp (hME hM1))
    have : 0 ≤ 1 - r₁⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)
    nlinarith
  have hp2 : P (uvec ψ₂) ≤ 0 := by
    have := hP_conv (uvec ψ₂) hr2 ((hmem _).mp (hME hM2))
    have : 0 ≤ 1 - r₂⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr2)
    nlinarith
  have hp3 : P (uvec ψ₃) < 0 := by
    have := hP_conv (uvec ψ₃) (le_of_lt hr3) ((hmem _).mp (hME hM3))
    have : 0 < 1 - r₃⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr3)
    nlinarith
  exact no_six_alt A₀ A₁ B₁ A₂ B₂ ![φ₁, ψ₁, φ₂, ψ₂, φ₃, ψ₃]
    (strictMono_fin6 h1 h2 h3 h4 h5) h6
    (by simpa [hP_trig] using hP_out _ hL1)
    (by simpa [hP_trig] using hp1)
    (by simpa [hP_trig] using hP_out _ hL2)
    (by simpa [hP_trig] using hp2)
    (by simpa [hP_trig] using hP_out _ hL3)
    (by simpa [hP_trig] using hp3)

/-- Symmetrization + four-node obstruction for origin-symmetric bodies. -/
private lemma hasNoEllipseBetween_of_four_symm {M L : Set Plane}
    (hMsym : IsOriginSymmetric M) (hLsym : IsOriginSymmetric L)
    (hLconv : Convex ℝ L)
    {φ₁ ψ₁ φ₂ ψ₂ r₁ r₂ : ℝ}
    (h1 : φ₁ < ψ₁) (h2 : ψ₁ < φ₂) (h3 : φ₂ < ψ₂) (h4 : ψ₂ < φ₁ + π)
    (hL1 : uvec φ₁ ∉ interior L) (hL2 : uvec φ₂ ∉ interior L)
    (hr1 : 1 ≤ r₁) (hr2 : 1 < r₂)
    (hM1 : r₁ • uvec ψ₁ ∈ M) (hM2 : r₂ • uvec ψ₂ ∈ M) :
    HasNoEllipseBetween M L := by
  rintro ⟨E, ⟨f, rfl⟩, hME, hEL⟩
  -- Symmetrize E to the origin-centered ellipse E₀ = f.linear '' closedBall 0 1
  let S : Plane ≃ₗ[ℝ] Plane := f.linear
  have hEL0 : S '' closedBall (0 : Plane) 1 ⊆ L := by
    rintro _ ⟨w, hw, rfl⟩
    have hpos : S w + f 0 ∈ L := by
      have hm : f w = S w + f 0 := by simpa [S, vadd_eq_add] using f.map_vadd (0 : Plane) w
      exact hm ▸ hEL ⟨w, hw, rfl⟩
    have hneg : S w - f 0 ∈ L := by
      have hmw : -w ∈ closedBall (0 : Plane) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hw
      have hm : f (-w) = -S w + f 0 := by
        simpa [S, vadd_eq_add] using f.map_vadd (0 : Plane) (-w)
      have h1 : -(f (-w)) ∈ L := (hLsym _).mp (hEL ⟨-w, hmw, rfl⟩)
      have h2 : -(f (-w)) = S w - f 0 := by rw [hm]; abel
      exact h2 ▸ h1
    have hmid : (1 / 2 : ℝ) • (S w + f 0) + (1 / 2 : ℝ) • (S w - f 0) = S w := by
      ext i; simp; ring
    exact hmid ▸ hLconv hpos hneg (by norm_num) (by norm_num) (by norm_num)
  have hME0 : ∀ z ∈ M, ‖S.symm z‖ ≤ 1 := by
    intro z hz
    rcases hME hz with ⟨w₁, hw₁, hw₁z⟩
    rcases hME ((hMsym z).mp hz) with ⟨w₂, hw₂, hw₂z⟩
    have h1 : S w₁ + f 0 = z := by
      rw [← hw₁z]; simpa [S, vadd_eq_add] using (f.map_vadd (0 : Plane) w₁).symm
    have h2 : S w₂ + f 0 = -z := by
      rw [← hw₂z]; simpa [S, vadd_eq_add] using (f.map_vadd (0 : Plane) w₂).symm
    have hdiff : S ((1 / 2 : ℝ) • (w₁ - w₂)) = z := by
      rw [map_smul, map_sub]
      ext i
      have hi1 := congrArg (fun p : Plane => p.ofLp i) h1
      have hi2 := congrArg (fun p : Plane => p.ofLp i) h2
      simp at hi1 hi2 ⊢; linarith
    have hsz : S.symm z = (1 / 2 : ℝ) • (w₁ - w₂) := S.symm_apply_eq.mpr hdiff.symm
    rw [hsz, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp only [mem_closedBall, dist_zero_right] at hw₁ hw₂
    have := norm_sub_le w₁ w₂
    linarith
  let Q : Plane → ℝ := fun z => ‖S.symm z‖ ^ 2 - 1
  have hQ_out : ∀ z : Plane, z ∉ interior L → 0 ≤ Q z := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hcont : Continuous Q :=
      (continuous_norm.comp S.symm.toLinearMap.continuous_of_finiteDimensional).pow 2 |>.sub
        continuous_const
    have hopen : IsOpen {w : Plane | Q w < 0} := isOpen_lt hcont continuous_const
    have hsub : {w : Plane | Q w < 0} ⊆ L := fun w hw =>
      hEL0 ⟨S.symm w, by
        rw [mem_closedBall, dist_zero_right]
        dsimp [Q] at hw; nlinarith [norm_nonneg (S.symm w)], S.apply_symm_apply w⟩
    exact hz (mem_interior.mpr ⟨{w | Q w < 0}, hsub, hopen, hlt⟩)
  let e1 : Plane := S.symm (mk2 1 0)
  let e2 : Plane := S.symm (mk2 0 1)
  let A₀ : ℝ := (‖e1‖ ^ 2 + ‖e2‖ ^ 2) / 2 - 1
  let A₁ : ℝ := (‖e1‖ ^ 2 - ‖e2‖ ^ 2) / 2
  let B₁ : ℝ := ⟪e1, e2⟫
  have hQ_trig : ∀ θ : ℝ, Q (uvec θ) = A₀ + A₁ * cos (2 * θ) + B₁ * sin (2 * θ) := by
    intro θ
    have hu : S.symm (uvec θ) = cos θ • e1 + sin θ • e2 := by
      have : uvec θ = cos θ • mk2 1 0 + sin θ • mk2 0 1 := by
        ext i; fin_cases i <;> simp [uvec]
      rw [this, map_add, map_smul, map_smul]
    dsimp [Q, A₀, A₁, B₁]
    rw [hu, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq e1,
      ← real_inner_self_eq_norm_sq e2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e2 e1, cos_two_mul', sin_two_mul]
    have hcs := cos_sq_add_sin_sq θ
    linear_combination ((⟪e1, e1⟫ + ⟪e2, e2⟫) / 2) * hcs
  have hq1 : Q (uvec ψ₁) ≤ 0 := by
    have hn := hME0 _ hM1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith)] at hn
    have hle : ‖S.symm (uvec ψ₁)‖ ≤ 1 := by nlinarith [norm_nonneg (S.symm (uvec ψ₁))]
    dsimp [Q]; nlinarith [norm_nonneg (S.symm (uvec ψ₁))]
  have hq2 : Q (uvec ψ₂) < 0 := by
    have hn := hME0 _ hM2
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith)] at hn
    have hlt : ‖S.symm (uvec ψ₂)‖ < 1 := by
      by_contra hge; push Not at hge; nlinarith
    dsimp [Q]; nlinarith [norm_nonneg (S.symm (uvec ψ₂))]
  exact no_four_alt A₀ A₁ B₁ ![2 * φ₁, 2 * ψ₁, 2 * φ₂, 2 * ψ₂]
    (strictMono_fin4 (by linarith) (by linarith) (by linarith))
    (show 2 * ψ₂ < 2 * φ₁ + 2 * π by linarith)
    (by simpa [hQ_trig] using hQ_out _ hL1)
    (by simpa [hQ_trig] using hq1)
    (by simpa [hQ_trig] using hQ_out _ hL2)
    (by simpa [hQ_trig] using hq2)

/-! ### Section 3: Determinant-extremal inscribed and circumscribed ellipses -/

private noncomputable def affMap (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) (p : Plane) : Plane :=
  matLin M p + v

private noncomputable def affEquivOf (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) (h : M.det ≠ 0) :
    Plane ≃ᵃ[ℝ] Plane :=
  (matEquiv M h).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v)

private lemma affEquivOf_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) (h : M.det ≠ 0)
    (p : Plane) : affEquivOf M v h p = affMap M v p := by
  simp [affEquivOf, affMap, vadd_eq_add, add_comm, ← matEquiv_toLinearMap M h]

private lemma affEquivOf_linear_det (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) (h : M.det ≠ 0) :
    (affEquivOf M v h).linear.toLinearMap.det = M.det := by
  have hl : (affEquivOf M v h).linear = matEquiv M h := by
    ext p : 1; rfl
  rw [hl, matEquiv_toLinearMap, matLin_det, Matrix.det_fin_two]

private lemma isCompact_mat_plane_of_bound {S : Set (Matrix (Fin 2) (Fin 2) ℝ × Plane)}
    (hclosed : IsClosed S) (B : ℝ)
    (hbd : ∀ x ∈ S, (∀ i j : Fin 2, |x.1 i j| ≤ B) ∧ ‖x.2‖ ≤ B) : IsCompact S := by
  let boxM : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (-B) B))
  have hbox : IsCompact (boxM ×ˢ closedBall (0 : Plane) B) :=
    (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
      (isCompact_closedBall 0 B)
  exact hbox.of_isClosed_subset hclosed (fun x hx =>
    ⟨fun i _ j _ => abs_le.mp ((hbd x hx).1 i j),
     by simpa [mem_closedBall, dist_zero_right] using (hbd x hx).2⟩)

private lemma continuous_matDet : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := by
  simp only [Matrix.det_fin_two]
  fun_prop

private lemma continuous_matLin_pair :
    Continuous (fun x : Matrix (Fin 2) (Fin 2) ℝ × Plane => matLin x.1 x.2) := by
  have heq : (fun x : Matrix (Fin 2) (Fin 2) ℝ × Plane => matLin x.1 x.2) =
      fun x => mk2 (x.1 0 0 * x.2.ofLp 0 + x.1 0 1 * x.2.ofLp 1)
        (x.1 1 0 * x.2.ofLp 0 + x.1 1 1 * x.2.ofLp 1) := by
    ext x i; rw [matLin_apply]
  rw [heq]
  have hc : ∀ i : Fin 2, Continuous (fun p : Plane => p.ofLp i) := continuous_ofLp
  have hm : ∀ i j : Fin 2, Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine continuous_mk2.comp (Continuous.prodMk ?_ ?_)
  · exact ((hm 0 0).comp continuous_fst).mul ((hc 0).comp continuous_snd) |>.add
      (((hm 0 1).comp continuous_fst).mul ((hc 1).comp continuous_snd))
  · exact ((hm 1 0).comp continuous_fst).mul ((hc 0).comp continuous_snd) |>.add
      (((hm 1 1).comp continuous_fst).mul ((hc 1).comp continuous_snd))

private lemma exists_max_inscribed {L : Set Plane} (hL : IsConvexBody L) :
    ∃ f : Plane ≃ᵃ[ℝ] Plane, f '' closedBall 0 1 ⊆ L ∧
      ∀ g : Plane ≃ᵃ[ℝ] Plane, g '' closedBall 0 1 ⊆ L →
        |g.linear.toLinearMap.det| ≤ |f.linear.toLinearMap.det| := by
  rcases hL with ⟨_, hLcomp, c, hc⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R, hLsub⟩ := hLcomp.isBounded.subset_closedBall (0 : Plane)
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ × Plane) :=
    {x | ∀ w ∈ closedBall (0 : Plane) 1, affMap x.1 x.2 w ∈ L}
  have hSclosed : IsClosed S := by
    have : S = ⋂ w ∈ closedBall (0 : Plane) 1,
        {x : Matrix (Fin 2) (Fin 2) ℝ × Plane | affMap x.1 x.2 w ∈ L} := by ext; simp [S]
    rw [this]
    refine isClosed_biInter (fun w _ => hLcomp.isClosed.preimage ?_)
    exact (continuous_matLin_pair.comp (continuous_fst.prodMk continuous_const)).add continuous_snd
  have hScomp : IsCompact S := isCompact_mat_plane_of_bound hSclosed (max (2 * |R|) |R|)
      (fun x hx => by
    have hv : ‖x.2‖ ≤ R := by
      have h0 : affMap x.1 x.2 0 ∈ L := hx 0 (by simp)
      simpa [affMap, mem_closedBall, dist_zero_right] using hLsub h0
    have hR0 : 0 ≤ R := (norm_nonneg x.2).trans hv
    have hcol : ∀ j : Fin 2, ∀ i : Fin 2, |x.1 i j| ≤ 2 * R := by
      intro j i
      let ej : Plane := if j = 0 then mk2 1 0 else mk2 0 1
      have hej : ej ∈ closedBall (0 : Plane) 1 := by
        fin_cases j <;> simp [ej, mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
          norm_sq_mk2]
      have h1 : ‖matLin x.1 ej + x.2‖ ≤ R := by
        simpa [affMap, mem_closedBall, dist_zero_right] using hLsub (hx ej hej)
      have h2 : ‖matLin x.1 ej‖ ≤ 2 * R := by
        have := norm_sub_le (matLin x.1 ej + x.2) x.2
        rw [add_sub_cancel_right] at this; linarith
      have h3 : |(matLin x.1 ej).ofLp i| ≤ ‖matLin x.1 ej‖ := by
        have := norm_sq_eq (matLin x.1 ej)
        fin_cases i
        · have : (matLin x.1 ej).ofLp 0 ^ 2 ≤ ‖matLin x.1 ej‖ ^ 2 := by nlinarith
          rwa [← sq_abs, sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)] at this
        · have : (matLin x.1 ej).ofLp 1 ^ 2 ≤ ‖matLin x.1 ej‖ ^ 2 := by nlinarith
          rwa [← sq_abs, sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)] at this
      have h4 : (matLin x.1 ej).ofLp i = x.1 i j := by
        fin_cases j <;> fin_cases i <;> simp [ej, matLin_apply]
      rw [← h4]; exact h3.trans h2
    refine ⟨fun i j => (hcol j i).trans (by rw [abs_of_nonneg hR0]; exact le_max_left _ _),
      hv.trans ((le_abs_self R).trans (le_max_right _ _))⟩)
  let x₀ : Matrix (Fin 2) (Fin 2) ℝ × Plane := (Matrix.of ![![r / 2, 0], ![0, r / 2]], c)
  have hx₀ : x₀ ∈ S := by
    intro w hw
    apply hball
    rw [mem_ball, dist_eq_norm]
    have hsub : affMap x₀.1 x₀.2 w - c = (r / 2) • w := by
      rw [affMap, matLin_apply]
      ext i; fin_cases i <;> simp [x₀]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [mem_closedBall, dist_zero_right] at hw
    nlinarith
  obtain ⟨xm, hxmS, hxm_max⟩ := hScomp.exists_isMaxOn ⟨x₀, hx₀⟩
    (continuous_abs.comp (continuous_matDet.comp continuous_fst)).continuousOn
  have hmax_le : ∀ y ∈ S, |y.1.det| ≤ |xm.1.det| := fun y hy => hxm_max hy
  have hdet_pos : 0 < |xm.1.det| := by
    have h0 : |x₀.1.det| = (r / 2) ^ 2 := by
      dsimp only [x₀]; rw [Matrix.det_fin_two]
      simp [sq, abs_of_pos (half_pos hr)]
    have hle : |x₀.1.det| ≤ |xm.1.det| := hmax_le x₀ hx₀
    nlinarith
  have hdet_ne : xm.1.det ≠ 0 := abs_pos.mp hdet_pos
  refine ⟨affEquivOf xm.1 xm.2 hdet_ne, ?_, fun g hg => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [affEquivOf_apply]; exact hxmS w hw
  · let Mg := linToMat g.linear.toLinearMap
    have hMgS : (Mg, g 0) ∈ S := by
      intro w hw
      have heq : affMap Mg (g 0) w = g w := by
        simp only [affMap, Mg, matLin_linToMat]
        simpa [vadd_eq_add] using (g.map_vadd (0 : Plane) w).symm
      rw [heq]; exact hg ⟨w, hw, rfl⟩
    have hle : |Mg.det| ≤ |xm.1.det| := hmax_le (Mg, g 0) hMgS
    have hgd : Mg.det = g.linear.toLinearMap.det := by
      rw [Matrix.det_fin_two, ← matLin_det, matLin_linToMat]
    rw [affEquivOf_linear_det, ← hgd]; exact hle

private lemma exists_max_inscribed_symm {L : Set Plane} (hL : IsConvexBody L)
    (hLsym : IsOriginSymmetric L) :
    ∃ f : Plane ≃ₗ[ℝ] Plane, f '' closedBall 0 1 ⊆ L ∧
      ∀ g : Plane ≃ₗ[ℝ] Plane, g '' closedBall 0 1 ⊆ L →
        |g.toLinearMap.det| ≤ |f.toLinearMap.det| := by
  obtain ⟨f, hfL, hfmax⟩ := exists_max_inscribed hL
  let S : Plane ≃ₗ[ℝ] Plane := f.linear
  refine ⟨S, ?_, fun g hg => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hp : S w + f 0 ∈ L := by
      have hm : f w = S w + f 0 := by simpa [S, vadd_eq_add] using f.map_vadd (0 : Plane) w
      exact hm ▸ hfL ⟨w, hw, rfl⟩
    have hn : S w - f 0 ∈ L := by
      have hmw : -w ∈ closedBall (0 : Plane) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hw
      have hm : f (-w) = -S w + f 0 := by
        simpa [S, vadd_eq_add] using f.map_vadd (0 : Plane) (-w)
      have h1 : -(f (-w)) ∈ L := (hLsym _).mp (hfL ⟨-w, hmw, rfl⟩)
      exact (show -(f (-w)) = S w - f 0 by rw [hm]; abel) ▸ h1
    have hmid : (1 / 2 : ℝ) • (S w + f 0) + (1 / 2 : ℝ) • (S w - f 0) = S w := by
      ext i; simp; ring
    exact hmid ▸ hL.1 hp hn (by norm_num) (by norm_num) (by norm_num)
  · have h := hfmax g.toAffineEquiv (by simpa using hg)
    have hgl : g.toAffineEquiv.linear = g := rfl
    rw [hgl] at h; exact h

private lemma exists_min_circumscribed {K : Set Plane} (hK : IsConvexBody K) :
    ∃ f : Plane ≃ᵃ[ℝ] Plane, K ⊆ f '' closedBall 0 1 ∧
      ∀ g : Plane ≃ᵃ[ℝ] Plane, K ⊆ g '' closedBall 0 1 →
        |f.linear.toLinearMap.det| ≤ |g.linear.toLinearMap.det| := by
  rcases hK with ⟨_, hKcomp, c, hc⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R, hKsub⟩ := hKcomp.isBounded.subset_closedBall (0 : Plane)
  have hRpos : 0 < max R 1 := by positivity
  let R' : ℝ := max R 1
  -- Maximize |M.det| over (M, v) with affMap M v '' K ⊆ closedBall 0 1
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ × Plane) :=
    {x | ∀ p ∈ K, affMap x.1 x.2 p ∈ closedBall (0 : Plane) 1}
  have hSclosed : IsClosed S := by
    have : S = ⋂ p ∈ K,
        {x : Matrix (Fin 2) (Fin 2) ℝ × Plane | affMap x.1 x.2 p ∈ closedBall 0 1} := by
      ext; simp [S]
    rw [this]
    refine isClosed_biInter (fun p _ => isClosed_closedBall.preimage ?_)
    exact (continuous_matLin_pair.comp (continuous_fst.prodMk continuous_const)).add continuous_snd
  let B : ℝ := 4 / r + 1 + 4 * ‖c‖ / r
  have hScomp : IsCompact S := isCompact_mat_plane_of_bound hSclosed B (fun x hx => by
    have hrc : ∀ w : Plane, ‖w‖ ≤ r / 2 → ‖matLin x.1 w‖ ≤ 1 := by
      intro w hw
      have hp : c + w ∈ K := hball (by rw [mem_ball, dist_eq_norm]; simp; linarith)
      have hm : c - w ∈ K := hball (by
        rw [mem_ball, dist_eq_norm, show c - w - c = -w by abel, norm_neg]; linarith)
      have h1 : ‖affMap x.1 x.2 (c + w)‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using hx _ hp
      have h2 : ‖affMap x.1 x.2 (c - w)‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using hx _ hm
      have hdiff : affMap x.1 x.2 (c + w) - affMap x.1 x.2 (c - w) = (2 : ℝ) • matLin x.1 w := by
        simp only [affMap, map_add, map_sub]; ext i; simp; ring
      have h3 := norm_sub_le (affMap x.1 x.2 (c + w)) (affMap x.1 x.2 (c - w))
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)] at h3
      linarith
    have hcol : ∀ i j : Fin 2, |x.1 i j| ≤ 2 / r := by
      intro i j
      let ej : Plane := if j = 0 then mk2 (r / 2) 0 else mk2 0 (r / 2)
      have hej : ‖ej‖ ≤ r / 2 := by
        have hsq : ‖ej‖ ^ 2 = (r / 2) ^ 2 := by fin_cases j <;> simp [ej, norm_sq_mk2]
        nlinarith [norm_nonneg ej]
      have h1 := hrc ej hej
      have h2 : (matLin x.1 ej).ofLp i = (r / 2) * x.1 i j := by
        fin_cases j <;> fin_cases i <;> simp [ej, matLin_apply] <;> ring
      have h3 : |(matLin x.1 ej).ofLp i| ≤ 1 := by
        have hnsq := norm_sq_eq (matLin x.1 ej)
        have hsq1 : ‖matLin x.1 ej‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (matLin x.1 ej)]
        have hcsq : (matLin x.1 ej).ofLp i ^ 2 ≤ 1 := by
          fin_cases i
          · change (matLin x.1 ej).ofLp 0 ^ 2 ≤ 1
            nlinarith [sq_nonneg ((matLin x.1 ej).ofLp 1)]
          · change (matLin x.1 ej).ofLp 1 ^ 2 ≤ 1
            nlinarith [sq_nonneg ((matLin x.1 ej).ofLp 0)]
        exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hcsq)
      rw [h2, abs_mul, abs_of_pos (half_pos hr)] at h3
      rw [le_div_iff₀ hr]; linarith
    have hMc : ‖matLin x.1 c‖ ≤ 4 * ‖c‖ / r := by
      have hcs : ∀ i : Fin 2, (matLin x.1 c).ofLp i ^ 2 ≤ 8 * (‖c‖ / r) ^ 2 := by
        intro i
        have h : (matLin x.1 c).ofLp i = x.1 i 0 * c.ofLp 0 + x.1 i 1 * c.ofLp 1 := by
          fin_cases i <;> simp [matLin_apply]
        rw [h]
        have s0 : (x.1 i 0 * c.ofLp 0) ^ 2 ≤ (2 / r) ^ 2 * c.ofLp 0 ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcol i 0) 2) (sq_nonneg _)
        have s1 : (x.1 i 1 * c.ofLp 1) ^ 2 ≤ (2 / r) ^ 2 * c.ofLp 1 ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcol i 1) 2) (sq_nonneg _)
        have hnsq := norm_sq_eq c
        have h2ab : (x.1 i 0 * c.ofLp 0 + x.1 i 1 * c.ofLp 1) ^ 2 ≤
            2 * ((x.1 i 0 * c.ofLp 0) ^ 2 + (x.1 i 1 * c.ofLp 1) ^ 2) := by
          nlinarith [sq_nonneg (x.1 i 0 * c.ofLp 0 - x.1 i 1 * c.ofLp 1)]
        have hcomb : 2 * ((2 / r) ^ 2 * (c.ofLp 0 ^ 2 + c.ofLp 1 ^ 2)) = 8 * (‖c‖ / r) ^ 2 := by
          rw [← hnsq]; ring
        linarith
      have hsq : ‖matLin x.1 c‖ ^ 2 ≤ (4 * ‖c‖ / r) ^ 2 := by
        rw [norm_sq_eq]
        have := hcs 0; have := hcs 1
        have heq : (4 * ‖c‖ / r) ^ 2 = 16 * (‖c‖ / r) ^ 2 := by ring
        linarith
      have hnn : 0 ≤ 4 * ‖c‖ / r := by positivity
      nlinarith [norm_nonneg (matLin x.1 c)]
    have hv : ‖x.2‖ ≤ 1 + 4 * ‖c‖ / r := by
      have hcK : c ∈ K := hball (mem_ball_self hr)
      have h1 : ‖matLin x.1 c + x.2‖ ≤ 1 := by
        simpa [affMap, mem_closedBall, dist_zero_right] using hx c hcK
      have h2 := norm_sub_le (matLin x.1 c + x.2) (matLin x.1 c)
      rw [add_sub_cancel_left] at h2; linarith
    refine ⟨fun i j => ?_, by dsimp [B]; linarith [div_pos (four_pos : (0 : ℝ) < 4) hr]⟩
    have := hcol i j
    have : 0 ≤ 4 * ‖c‖ / r := by positivity
    have : 2 / r ≤ 4 / r := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hr)
    dsimp [B]; linarith)
  let x₀ : Matrix (Fin 2) (Fin 2) ℝ × Plane := (Matrix.of ![![R'⁻¹, 0], ![0, R'⁻¹]], 0)
  have hx₀ : x₀ ∈ S := by
    intro p hp
    rw [mem_closedBall, dist_zero_right]
    have heq : affMap x₀.1 x₀.2 p = R'⁻¹ • p := by
      rw [affMap, matLin_apply]
      ext i; fin_cases i <;> simp [x₀]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hRpos))]
    have hpR : ‖p‖ ≤ R' :=
      (by simpa [mem_closedBall, dist_zero_right] using hKsub hp : ‖p‖ ≤ R).trans
        (le_max_left R 1)
    exact (mul_le_mul_of_nonneg_left hpR (inv_nonneg.mpr (le_of_lt hRpos))).trans
      (by rw [inv_mul_cancel₀ (ne_of_gt hRpos)])
  obtain ⟨xm, hxmS, hxm_max⟩ := hScomp.exists_isMaxOn ⟨x₀, hx₀⟩
    (continuous_abs.comp (continuous_matDet.comp continuous_fst)).continuousOn
  have hmax_le : ∀ y ∈ S, |y.1.det| ≤ |xm.1.det| := fun y hy => hxm_max hy
  have hdet_pos : 0 < |xm.1.det| := by
    have h0 : 0 < |x₀.1.det| := by
      have hRne : R' ≠ 0 := ne_of_gt hRpos
      dsimp only [x₀]; rw [Matrix.det_fin_two]; simp [hRne]
    exact lt_of_lt_of_le h0 (hmax_le x₀ hx₀)
  have hdet_ne : xm.1.det ≠ 0 := abs_pos.mp hdet_pos
  let h_eq : Plane ≃ᵃ[ℝ] Plane := affEquivOf xm.1 xm.2 hdet_ne
  have hdet_inv : ∀ e : Plane ≃ᵃ[ℝ] Plane,
      |e.symm.linear.toLinearMap.det| = |e.linear.toLinearMap.det|⁻¹ := by
    intro e
    have hmul : e.symm.linear.toLinearMap.det * e.linear.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have : e.symm.linear.toLinearMap.comp e.linear.toLinearMap = LinearMap.id := by
        ext p; simp
      rw [this, LinearMap.det_id]
    have habs : |e.symm.linear.toLinearMap.det| * |e.linear.toLinearMap.det| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    exact eq_inv_of_mul_eq_one_left habs
  refine ⟨h_eq.symm, ?_, fun g hg => ?_⟩
  · intro p hp
    refine ⟨h_eq p, ?_, h_eq.symm_apply_apply p⟩
    rw [show h_eq p = affMap xm.1 xm.2 p from affEquivOf_apply _ _ _ _]
    exact hxmS p hp
  · let Mg := linToMat g.symm.linear.toLinearMap
    have hMgS : (Mg, g.symm 0) ∈ S := by
      intro p hp
      have heq : affMap Mg (g.symm 0) p = g.symm p := by
        simp only [affMap, Mg, matLin_linToMat]
        simpa [vadd_eq_add] using (g.symm.map_vadd (0 : Plane) p).symm
      rw [heq]
      rcases hg hp with ⟨w, hw, rfl⟩
      simpa using hw
    have hle : |Mg.det| ≤ |xm.1.det| := hmax_le (Mg, g.symm 0) hMgS
    have hMg_det : Mg.det = g.symm.linear.toLinearMap.det := by
      rw [Matrix.det_fin_two, ← matLin_det, matLin_linToMat]
    have hxm_det : xm.1.det = h_eq.linear.toLinearMap.det :=
      (affEquivOf_linear_det xm.1 xm.2 hdet_ne).symm
    rw [hMg_det, hxm_det, hdet_inv g] at hle
    rw [hdet_inv h_eq]
    have hg_pos : 0 < |g.linear.toLinearMap.det| := by
      have hmul : g.symm.linear.toLinearMap.det * g.linear.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp]
        have : g.symm.linear.toLinearMap.comp g.linear.toLinearMap = LinearMap.id := by ext p; simp
        rw [this, LinearMap.det_id]
      exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hmul)
    have hh_pos : 0 < |h_eq.linear.toLinearMap.det| := by rwa [← hxm_det]
    refine (inv_le_iff_one_le_mul₀' hh_pos).mpr ?_
    have h1 : 1 ≤ |g.linear.toLinearMap.det| * |h_eq.linear.toLinearMap.det| :=
      (inv_le_iff_one_le_mul₀' hg_pos).mp hle
    linarith

private lemma exists_min_circumscribed_symm {K : Set Plane} (hK : IsConvexBody K)
    (hKsym : IsOriginSymmetric K) :
    ∃ f : Plane ≃ₗ[ℝ] Plane, K ⊆ f '' closedBall 0 1 ∧
      ∀ g : Plane ≃ₗ[ℝ] Plane, K ⊆ g '' closedBall 0 1 →
        |f.toLinearMap.det| ≤ |g.toLinearMap.det| := by
  obtain ⟨f, hKf, hfmin⟩ := exists_min_circumscribed hK
  let S : Plane ≃ₗ[ℝ] Plane := f.linear
  refine ⟨S, ?_, fun g hg => ?_⟩
  · intro z hz
    rcases hKf hz with ⟨w₁, hw₁, hw₁z⟩
    rcases hKf ((hKsym z).mp hz) with ⟨w₂, hw₂, hw₂z⟩
    have h1 : S w₁ + f 0 = z := by
      rw [← hw₁z]; simpa [S, vadd_eq_add] using (f.map_vadd (0 : Plane) w₁).symm
    have h2 : S w₂ + f 0 = -z := by
      rw [← hw₂z]; simpa [S, vadd_eq_add] using (f.map_vadd (0 : Plane) w₂).symm
    refine ⟨(1 / 2 : ℝ) • (w₁ - w₂), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp only [mem_closedBall, dist_zero_right] at hw₁ hw₂
      have := norm_sub_le w₁ w₂; linarith
    · rw [map_smul, map_sub]
      ext i
      have hi1 := congrArg (fun p : Plane => p.ofLp i) h1
      have hi2 := congrArg (fun p : Plane => p.ofLp i) h2
      simp at hi1 hi2 ⊢; linarith
  · have h := hfmin g.toAffineEquiv (by simpa using hg)
    have hgl : g.toAffineEquiv.linear = g := rfl
    rw [hgl] at h; exact h

/-! ### Section 4: Unit-circle contact sets, circular gaps, and gap bounds -/

private lemma extract_open_gap {S : Set ℝ} (hclosed : IsClosed S)
    (hper : ∀ θ, θ ∈ S ↔ θ + 2 * π ∈ S) (hne : S.Nonempty)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∉ S) :
    ∃ μ α : ℝ, 0 < α ∧ μ - α ∈ S ∧ μ + α ∈ S ∧ ∀ t ∈ Ioo (-α) α, μ + t ∉ S := by
  rcases hne with ⟨s₀, hs₀⟩
  have hshift : ∀ k : ℤ, s₀ + k * (2 * π) ∈ S := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hs₀
    | succ m ih =>
      have : s₀ + ↑((m : ℤ) + 1) * (2 * π) = s₀ + ↑(m : ℤ) * (2 * π) + 2 * π := by
        push_cast; ring
      rw [this]; exact (hper _).mp ih
    | pred m ih =>
      have : s₀ + ↑(-(m : ℤ) - 1) * (2 * π) + 2 * π = s₀ + ↑(-(m : ℤ)) * (2 * π) := by
        push_cast; ring
      exact (hper _).mpr (by rwa [this])
  let A : Set ℝ := S ∩ Iic θ₀
  let B : Set ℝ := S ∩ Ici θ₀
  have hAne : A.Nonempty := by
    let k : ℤ := -⌈(s₀ - θ₀) / (2 * π)⌉
    refine ⟨s₀ + k * (2 * π), hshift k, ?_⟩
    have hk := (div_le_iff₀ (show (0 : ℝ) < 2 * π by positivity)).mp
      (Int.le_ceil ((s₀ - θ₀) / (2 * π)))
    change s₀ + ↑k * (2 * π) ≤ θ₀
    simp only [k, Int.cast_neg]; linarith
  have hBne : B.Nonempty := by
    let k : ℤ := ⌈(θ₀ - s₀) / (2 * π)⌉
    refine ⟨s₀ + k * (2 * π), hshift k, ?_⟩
    have hk := (div_le_iff₀ (show (0 : ℝ) < 2 * π by positivity)).mp
      (Int.le_ceil ((θ₀ - s₀) / (2 * π)))
    change θ₀ ≤ s₀ + ↑k * (2 * π); linarith
  have hAclosed : IsClosed A := hclosed.inter isClosed_Iic
  have hBclosed : IsClosed B := hclosed.inter isClosed_Ici
  have h1mem : sSup A ∈ A := hAclosed.csSup_mem hAne ⟨θ₀, fun _ h => h.2⟩
  have h2mem : sInf B ∈ B := hBclosed.csInf_mem hBne ⟨θ₀, fun _ h => h.2⟩
  have h1lt : sSup A < θ₀ := lt_of_le_of_ne h1mem.2 (fun h => hθ₀ (h ▸ h1mem.1))
  have h2gt : θ₀ < sInf B := lt_of_le_of_ne h2mem.2 (fun h => hθ₀ (h.symm ▸ h2mem.1))
  let μ := (sSup A + sInf B) / 2
  let α := (sInf B - sSup A) / 2
  refine ⟨μ, α, by dsimp [α]; linarith, ?_, ?_, fun t ht => ?_⟩
  · convert h1mem.1 using 1; dsimp [μ, α]; ring
  · convert h2mem.1 using 1; dsimp [μ, α]; ring
  · intro hmem
    rcases le_total (μ + t) θ₀ with hle | hge
    · have : μ + t ≤ sSup A := le_csSup ⟨θ₀, fun _ h => h.2⟩ (show μ + t ∈ A from ⟨hmem, hle⟩)
      dsimp [μ, α] at ht this; linarith [ht.1]
    · have : sInf B ≤ μ + t := csInf_le ⟨θ₀, fun _ h => h.2⟩ (show μ + t ∈ B from ⟨hmem, hge⟩)
      dsimp [μ, α] at ht this; linarith [ht.2]

private lemma contact_K_props {K : Set Plane} (hK : IsConvexBody K)
    (hsub : K ⊆ closedBall 0 1) (hne_ball : K ≠ closedBall 0 1)
    (hmin : ∀ g : Plane ≃ₗ[ℝ] Plane, K ⊆ g '' closedBall 0 1 → 1 ≤ |g.toLinearMap.det|) :
    IsClosed {θ : ℝ | uvec θ ∈ K} ∧ ({θ : ℝ | uvec θ ∈ K}).Nonempty ∧
      ∃ θ₀ : ℝ, uvec θ₀ ∉ K := by
  refine ⟨hK.2.1.isClosed.preimage continuous_uvec, ?_, ?_⟩
  · by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hKne : K.Nonempty := hK.2.2.mono interior_subset
    obtain ⟨pm, hpmK, hpm_max⟩ := hK.2.1.exists_isMaxOn hKne continuous_norm.continuousOn
    have hlt1 : ‖pm‖ < 1 := by
      refine lt_of_le_of_ne (by simpa [mem_closedBall, dist_zero_right] using hsub hpmK) ?_
      intro h1
      obtain ⟨θ, _, hθ⟩ := exists_uvec_eq pm h1 0
      have : θ ∈ ({θ : ℝ | uvec θ ∈ K} : Set ℝ) := by change uvec θ ∈ K; rwa [hθ]
      rw [hempty] at this; exact this
    let s : ℝ := (1 + ‖pm‖) / 2
    have hs0 : 0 < s := by have := norm_nonneg pm; dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    let g : Plane ≃ₗ[ℝ] Plane := matEquiv (Matrix.of ![![s, 0], ![0, s]]) (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
    have hKg : K ⊆ g '' closedBall 0 1 := by
      intro p hp
      refine ⟨s⁻¹ • p, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hple : ‖p‖ ≤ ‖pm‖ := hpm_max hp
        rw [inv_mul_le_iff₀ hs0]; dsimp [s]; linarith
      · change g.toLinearMap (s⁻¹ • p) = p
        dsimp only [g]; rw [matEquiv_toLinearMap, matLin_apply]
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ (ne_of_gt hs0)]
    have hdet : |g.toLinearMap.det| = s ^ 2 := by
      dsimp only [g]; rw [matEquiv_toLinearMap, matLin_det]; simp [sq, abs_of_pos hs0]
    have := hmin g hKg; rw [hdet] at this; nlinarith
  · by_contra hall; push Not at hall
    apply hne_ball
    refine Subset.antisymm hsub (fun p hp => ?_)
    rw [mem_closedBall, dist_zero_right] at hp
    by_cases hp0 : p = 0
    · subst hp0
      have : (1 / 2 : ℝ) • uvec 0 + (1 / 2 : ℝ) • uvec π = 0 := by
        rw [show π = 0 + π by ring, uvec_add_pi]; ext i; simp
      exact this ▸ hK.1 (hall 0) (hall π) (by norm_num) (by norm_num) (by norm_num)
    · have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let w : Plane := ‖p‖⁻¹ • p
      have hw : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hn)]
      obtain ⟨θ, _, hθ⟩ := exists_uvec_eq w hw 0
      have hpos : w ∈ K := hθ ▸ hall θ
      have hneg : -w ∈ K := by rw [← hθ, ← uvec_add_pi]; exact hall (θ + π)
      have hcomb : ((1 + ‖p‖) / 2) • w + ((1 - ‖p‖) / 2) • (-w) = p := by
        have hpw : ‖p‖ • w = p := smul_inv_smul₀ (ne_of_gt hn) p
        calc ((1 + ‖p‖) / 2) • w + ((1 - ‖p‖) / 2) • (-w)
            = ‖p‖ • w := by ext i; simp; ring
          _ = p := hpw
      exact hcomb ▸ hK.1 hpos hneg (by linarith) (by linarith) (by ring)

private lemma contact_L_props {L : Set Plane} (hL : IsConvexBody L)
    (hsub : closedBall 0 1 ⊆ L) (hne_ball : L ≠ closedBall 0 1)
    (hmax : ∀ g : Plane ≃ₗ[ℝ] Plane, g '' closedBall 0 1 ⊆ L → |g.toLinearMap.det| ≤ 1) :
    IsClosed {θ : ℝ | uvec θ ∉ interior L} ∧ ({θ : ℝ | uvec θ ∉ interior L}).Nonempty ∧
      ∃ θ₀ : ℝ, uvec θ₀ ∈ interior L := by
  refine ⟨isOpen_interior.isClosed_compl.preimage continuous_uvec, ?_, ?_⟩
  · by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsphere : sphere (0 : Plane) 1 ⊆ interior L := by
      intro p hp
      obtain ⟨θ, _, hθ⟩ := exists_uvec_eq p (by simpa using hp) 0
      by_contra hni
      have : θ ∈ ({θ : ℝ | uvec θ ∉ interior L} : Set ℝ) := by
        change uvec θ ∉ interior L; rwa [hθ]
      rw [hempty] at this; exact this
    have hsc : IsCompact (sphere (0 : Plane) 1) := isCompact_sphere 0 1
    obtain ⟨ε, hε, hthick⟩ := hsc.exists_thickening_subset_open isOpen_interior hsphere
    let s : ℝ := 1 + ε / 2
    have hs1 : 1 < s := by dsimp [s]; linarith
    let g : Plane ≃ₗ[ℝ] Plane := matEquiv (Matrix.of ![![s, 0], ![0, s]]) (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
    have hgL : g '' closedBall 0 1 ⊆ L := by
      rintro _ ⟨w, hw, rfl⟩
      have hgw : g w = s • w := by
        change g.toLinearMap w = s • w
        dsimp only [g]; rw [matEquiv_toLinearMap, matLin_apply]; ext i; fin_cases i <;> simp
      rw [hgw]
      rw [mem_closedBall, dist_zero_right] at hw
      by_cases hsw : ‖s • w‖ ≤ 1
      · exact hsub (by simpa [mem_closedBall, dist_zero_right] using hsw)
      · push Not at hsw
        have hw0 : w ≠ 0 := by rintro rfl; simp at hsw; linarith
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let z : Plane := ‖w‖⁻¹ • w
        have hz : z ∈ sphere (0 : Plane) 1 := by
          simp [z, norm_smul, inv_mul_cancel₀ (ne_of_gt hwn)]
        refine interior_subset (hthick (Metric.mem_thickening_iff.mpr ⟨z, hz, ?_⟩))
        have hdiff : s • w - z = (s * ‖w‖ - 1) • z := by
          have hwz : w = ‖w‖ • z := (smul_inv_smul₀ (ne_of_gt hwn) w).symm
          calc s • w - z = s • (‖w‖ • z) - (1 : ℝ) • z := by rw [← hwz, one_smul]
            _ = (s * ‖w‖ - 1) • z := by rw [smul_smul, sub_smul]
        have hswn : 1 < s * ‖w‖ := by
          rwa [norm_smul, Real.norm_of_nonneg (by linarith)] at hsw
        rw [dist_eq_norm, hdiff, norm_smul, show ‖z‖ = 1 by simpa using hz, mul_one,
          Real.norm_of_nonneg (by linarith)]
        dsimp [s]; nlinarith
    have hdet : |g.toLinearMap.det| = s ^ 2 := by
      dsimp only [g]; rw [matEquiv_toLinearMap, matLin_det]
      simp [sq, abs_of_pos (by linarith : 0 < s)]
    have := hmax g hgL; rw [hdet] at this; nlinarith
  · have hz_ex : ∃ z ∈ L, 1 < ‖z‖ := by
      by_contra hall; push Not at hall
      exact hne_ball (Subset.antisymm
        (fun z hz => by simpa [mem_closedBall, dist_zero_right] using hall z hz) hsub)
    rcases hz_ex with ⟨z, hzL, hzn⟩
    have ht0 : 0 < ‖z‖⁻¹ := inv_pos.mpr (by linarith)
    have ht1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hzn
    let w : Plane := ‖z‖⁻¹ • z
    have hw1 : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    obtain ⟨θ₀, _, hθ₀⟩ := exists_uvec_eq w hw1 0
    refine ⟨θ₀, hθ₀.symm ▸ mem_interior.mpr ⟨ball w ((1 - ‖z‖⁻¹) / 2), ?_, isOpen_ball,
      mem_ball_self (by linarith)⟩⟩
    intro q hq
    rw [mem_ball, dist_eq_norm] at hq
    let y : Plane := (1 - ‖z‖⁻¹)⁻¹ • (q - w)
    have hy : y ∈ L := hsub (by
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rw [inv_mul_le_iff₀ (by linarith)]; linarith)
    have hcomb : ‖z‖⁻¹ • z + (1 - ‖z‖⁻¹) • y = q := by
      simp only [y, smul_inv_smul₀ (show (1 - ‖z‖⁻¹) ≠ 0 by linarith), w, add_sub_cancel]
    exact hcomb ▸ hL.1 hzL hy (le_of_lt ht0) (by linarith) (by ring)

/-- Every open gap of `C_K` has half-width `α ≤ π / 3`. -/
private lemma gap_K_le_pi_div_three {K : Set Plane} (hK : IsConvexBody K)
    (hsub : K ⊆ closedBall 0 1)
    (hmin : ∀ g : Plane ≃ᵃ[ℝ] Plane, K ⊆ g '' closedBall 0 1 →
      1 ≤ |g.linear.toLinearMap.det|)
    {μ α : ℝ} (hα : 0 < α) (hgap : ∀ t ∈ Ioo (-α) α, uvec (μ + t) ∉ K) :
    α ≤ π / 3 := by
  by_contra hgt; push Not at hgt
  -- Rotate K by -μ so the gap is (-α, α)
  let K' : Set Plane := rotEquiv (-μ) '' K
  have hK'comp : IsCompact K' :=
    hK.2.1.image (rotEquiv (-μ)).toLinearMap.continuous_of_finiteDimensional
  have hK'sub : K' ⊆ closedBall 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    simpa [mem_closedBall, dist_zero_right, norm_rotEquiv] using hsub hp
  have hx_lt : ∀ p ∈ K', ‖p‖ = 1 → p.ofLp 0 < 1 / 2 := by
    intro p hpK' hp1
    obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq p hp1 (-π)
    have hnotin : θ ∉ Ioo (-α) α := by
      intro hmem
      rcases hpK' with ⟨q, hqK, hqp⟩
      have hq : q = uvec (μ + θ) := by
        have := congrArg (rotEquiv μ) (hqp.trans hθ.symm)
        rw [rotEquiv_uvec] at this
        have hlhs : rotEquiv μ (rotEquiv (-μ) q) = q := by
          rw [← rotEquiv_symm, LinearEquiv.apply_symm_apply]
        exact hlhs ▸ this
      exact hgap θ hmem (hq ▸ hqK)
    have habs : min α π ≤ |θ| := by
      rw [le_abs]
      by_cases hlt : θ < 0
      · right; have : ¬ (-α < θ) := fun h => hnotin ⟨h, by linarith⟩
        have := min_le_left α π; linarith
      · left; have : ¬ (θ < α) := fun h => hnotin ⟨by linarith, h⟩
        have := min_le_left α π; linarith
    have hle_pi : |θ| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
    have hgt3 : π / 3 < |θ| := lt_of_lt_of_le (lt_min hgt (by linarith [pi_pos])) habs
    have hcos : cos |θ| < cos (π / 3) :=
      cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hgt3
    rw [cos_pi_div_three, cos_abs] at hcos
    have hx : p.ofLp 0 = cos θ := by rw [← hθ]; rfl
    rwa [hx]
  -- Choose c0 in [-1, 1/2) bounding x on K' ∩ S¹, then choose η > 0
  let c0 : ℝ := if α < π then cos α else -1
  have hc0_lt : c0 < 1 / 2 := by
    dsimp [c0]; split_ifs with h
    · rw [← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (le_of_lt h) hgt
    · norm_num
  have hc0_ge : -1 ≤ c0 := by
    dsimp [c0]; split_ifs with h
    · exact neg_one_le_cos α
    · norm_num
  have hx_le : ∀ p ∈ K', ‖p‖ = 1 → p.ofLp 0 ≤ c0 := by
    intro p hpK' hp1
    obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq p hp1 (-π)
    have hnotin : θ ∉ Ioo (-α) α := by
      intro hmem
      rcases hpK' with ⟨q, hqK, hqp⟩
      have hq : q = uvec (μ + θ) := by
        have := congrArg (rotEquiv μ) (hqp.trans hθ.symm)
        rw [rotEquiv_uvec] at this
        have hlhs : rotEquiv μ (rotEquiv (-μ) q) = q := by
          rw [← rotEquiv_symm, LinearEquiv.apply_symm_apply]
        exact hlhs ▸ this
      exact hgap θ hmem (hq ▸ hqK)
    have hx : p.ofLp 0 = cos θ := by rw [← hθ]; rfl
    rw [hx]; dsimp [c0]; split_ifs with h
    · have habs : α ≤ |θ| := by
        by_contra hlt; exact hnotin (abs_lt.mp (not_le.mp hlt))
      rw [← cos_abs]
      exact cos_le_cos_of_nonneg_of_le_pi (le_of_lt hα) (abs_le.mpr ⟨by linarith, by linarith⟩) habs
    · have : θ = -π := by
        by_contra hne
        have : -π < θ := lt_of_le_of_ne hlo (Ne.symm hne)
        exact hnotin ⟨by linarith, by linarith⟩
      rw [this, cos_neg, cos_pi]
  let η : ℝ := if -1 < c0 then min (1 / 4) (-(2 * c0 - 1) * (c0 + 1) / 10) else 1 / 4
  have hη0 : 0 < η := by
    dsimp [η]; split_ifs with h
    · refine lt_min (by norm_num) ?_
      have : 0 < -(2 * c0 - 1) * (c0 + 1) := by nlinarith
      positivity
    · norm_num
  have hη_le : η ≤ 1 / 4 := by
    dsimp [η]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hpoly_neg : ∀ x ∈ Icc (-1 : ℝ) c0, (2 + 2 * η) * x ^ 2 + (1 + 3 * η) * x - 1 < 0 := by
    intro x ⟨hx1, hx2⟩
    have hf_left : (2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1 < 0 := by linarith
    have hf_right : (2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1 < 0 := by
      dsimp [η] at *
      split_ifs with h
      · have hle : min (1 / 4) (-(2 * c0 - 1) * (c0 + 1) / 10) ≤
            -(2 * c0 - 1) * (c0 + 1) / 10 := min_le_right _ _
        have he0 : 0 ≤ min (1 / 4) (-(2 * c0 - 1) * (c0 + 1) / 10) := by
          have : 0 < -(2 * c0 - 1) * (c0 + 1) := by nlinarith
          exact le_min (by norm_num) (by linarith)
        have hc02 : c0 ^ 2 ≤ 1 := by nlinarith
        have h2c0 : 2 * c0 ^ 2 + 3 * c0 ≤ 5 := by nlinarith
        nlinarith
      · have : c0 = -1 := by linarith
        rw [this]; norm_num
    -- By convexity of a*x^2 + b*x - 1 (a = 2 + 2*η > 0) on [-1, c0]
    by_cases heq : c0 = -1
    · have : x = -1 := by linarith
      rwa [this]
    · have hlt : -1 < c0 := lt_of_le_of_ne hc0_ge (Ne.symm heq)
      have hpos : 0 < c0 + 1 := by linarith
      have hdiff : (2 + 2 * η) * x ^ 2 + (1 + 3 * η) * x - 1 ≤
          ((c0 - x) / (c0 + 1)) * ((2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1) +
          ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1) := by
        rw [← sub_nonpos]
        have hid : (2 + 2 * η) * x ^ 2 + (1 + 3 * η) * x - 1 -
            (((c0 - x) / (c0 + 1)) * ((2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1) +
            ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1)) =
            (2 + 2 * η) * (x + 1) * (x - c0) := by field_simp [ne_of_gt hpos]; ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
      have h1 : ((c0 - x) / (c0 + 1)) * ((2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (le_of_lt hpos)) (le_of_lt hf_left)
      have h2 : ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (by linarith) (le_of_lt hpos)) (le_of_lt hf_right)
      by_cases hx_eq : x = -1
      · rwa [hx_eq]
      · have h2s : ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1) < 0 :=
          mul_neg_of_pos_of_neg (div_pos (by linarith [lt_of_le_of_ne hx1 (Ne.symm hx_eq)]) hpos)
            hf_right
        linarith
  let Mδ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun δ => ![![1 + (1 + 2 * η) * δ, 0], ![0, 1 - δ]]
  let vδ : ℝ → Plane := fun δ => mk2 ((1 + 3 * η) * δ) 0
  -- Choose δ small enough that det (Mδ δ) > 1 as well
  have hdet_gt : ∀ δ : ℝ, 0 < δ → δ < 2 * η / (1 + 2 * η) → 1 < (Mδ δ).det := by
    intro δ hδ hlt
    rw [Matrix.det_fin_two]
    simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [lt_div_iff₀ (by linarith)] at hlt
    nlinarith
  let δmax : ℝ := min (1 / 2) (2 * η / (1 + 2 * η))
  have hδmax : 0 < δmax := lt_min (by norm_num) (by positivity)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < δmax ∧
      ∀ p ∈ K', ‖affMap (Mδ δ) (vδ δ) p‖ ≤ 1 := by
    by_contra hno; push Not at hno
    let δn : ℕ → ℝ := fun n => δmax / ((n : ℝ) + 2)
    have hδp : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
    have hpn : ∀ n : ℕ, ∃ p ∈ K', 1 < ‖affMap (Mδ (δn n)) (vδ (δn n)) p‖ := fun n =>
      hno (δn n) (hδp n) (by
        dsimp [δn]; rw [div_lt_iff₀ (by positivity)]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    choose pn hpnK' hpn_gt using hpn
    obtain ⟨p₀, hp₀K', φ, hφmono, hφlim⟩ := hK'comp.tendsto_subseq hpnK'
    have hδlim : Tendsto (δn ∘ φ) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => δmax * ((n : ℝ) + 2)⁻¹) atTop (nhds (δmax * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_mul δmax
      simpa [δn, div_eq_mul_inv] using h1.comp hφmono.tendsto_atTop
    have hexp2 : ∀ (δ : ℝ) (p : Plane), 0 < δ → ‖p‖ ≤ 1 →
        ‖affMap (Mδ δ) (vδ δ) p‖ ^ 2 ≤
          ‖p‖ ^ 2 + 2 * δ * ((1 + 2 * η) * p.ofLp 0 ^ 2 + (1 + 3 * η) * p.ofLp 0 - p.ofLp 1 ^ 2) +
          25 * δ ^ 2 := by
      intro δ p hδ hp1
      have hsq : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 ≤ 1 := by
        rw [← norm_sq_eq]; nlinarith [norm_nonneg p]
      have hxp : |p.ofLp 0| ≤ 1 :=
        abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
      rcases abs_le.mp hxp with ⟨_, _⟩
      rw [affMap, matLin_apply, ← mk2_add, norm_sq_mk2]
      simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, zero_add]
      rw [norm_sq_eq]
      have hd1 : ((1 + 2 * η) * p.ofLp 0 + (1 + 3 * η)) ^ 2 ≤ 24 := by
        have habs : |(1 + 2 * η) * p.ofLp 0 + (1 + 3 * η)| ≤ 4 := by
          rw [abs_le]; constructor <;> nlinarith
        rcases abs_le.mp habs with ⟨_, _⟩; nlinarith
      nlinarith [sq_nonneg δ, sq_nonneg (p.ofLp 1)]
    have hc0 : Continuous (fun p : Plane => p.ofLp 0) :=
      continuous_ofLp 0
    have hc1 : Continuous (fun p : Plane => p.ofLp 1) :=
      continuous_ofLp 1
    have hlim0 := hc0.continuousAt.tendsto.comp hφlim
    have hlim1 := hc1.continuousAt.tendsto.comp hφlim
    have hp₀_norm : ‖p₀‖ = 1 := by
      refine le_antisymm (by simpa [mem_closedBall, dist_zero_right] using hK'sub hp₀K') ?_
      have hlim := ((continuous_norm.pow 2).continuousAt.tendsto.comp hφlim).add
        (((hδlim.const_mul 2).mul (((hlim0.pow 2).const_mul (1 + 2 * η)).add
          (hlim0.const_mul (1 + 3 * η)) |>.sub (hlim1.pow 2))).add ((hδlim.pow 2).const_mul 25))
      have h1 : (1 : ℝ) ≤ ‖p₀‖ ^ 2 := ge_of_tendsto' (by simpa using hlim) (fun k => by
        have := hexp2 (δn (φ k)) (pn (φ k)) (hδp _)
          (by simpa [mem_closedBall, dist_zero_right] using hK'sub (hpnK' (φ k)))
        have := hpn_gt (φ k); nlinarith)
      nlinarith [norm_nonneg p₀]
    have hslim := ((((hlim0.pow 2).const_mul (1 + 2 * η)).add
      (hlim0.const_mul (1 + 3 * η)) |>.sub (hlim1.pow 2)).const_mul 2).add (hδlim.const_mul 25)
    have hge0 : 0 ≤ 2 * ((1 + 2 * η) * p₀.ofLp 0 ^ 2 + (1 + 3 * η) * p₀.ofLp 0 - p₀.ofLp 1 ^ 2) :=
      ge_of_tendsto' (by simpa using hslim) (fun k => by
        have hp := hδp (φ k)
        have hpn1 : ‖pn (φ k)‖ ≤ 1 := by
          simpa [mem_closedBall, dist_zero_right] using hK'sub (hpnK' (φ k))
        have hbd := hexp2 (δn (φ k)) (pn (φ k)) hp hpn1
        have hgt1 := hpn_gt (φ k)
        have hsq1 : ‖pn (φ k)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (pn (φ k))]
        exact le_of_lt ((mul_pos_iff_of_pos_left hp).mp (by nlinarith)))
    have hp₀_sq : p₀.ofLp 1 ^ 2 = 1 - p₀.ofLp 0 ^ 2 := by
      have := norm_sq_eq p₀; rw [hp₀_norm] at this; linarith
    have hneg := hpoly_neg (p₀.ofLp 0)
      ⟨by nlinarith [sq_nonneg (p₀.ofLp 1)], hx_le p₀ hp₀K' hp₀_norm⟩
    rw [hp₀_sq] at hge0; linarith
  obtain ⟨δ, hδ0, hδlt, hδK'⟩ := hex_δ
  have hdgt : 1 < (Mδ δ).det := hdet_gt δ hδ0 (lt_of_lt_of_le hδlt (min_le_right _ _))
  let h_aff : Plane ≃ᵃ[ℝ] Plane :=
    (rotEquiv (-μ)).toAffineEquiv.trans (affEquivOf (Mδ δ) (vδ δ) (by linarith))
  have hKsub_g : K ⊆ h_aff.symm '' closedBall 0 1 := fun p hp =>
    ⟨h_aff p, by
      rw [mem_closedBall, dist_zero_right]
      exact hδK' (rotEquiv (-μ) p) ⟨p, hp, rfl⟩ |> fun h => by
        simpa [h_aff, affEquivOf_apply] using h, h_aff.symm_apply_apply p⟩
  have hhdet : h_aff.linear.toLinearMap.det = (Mδ δ).det := by
    have hl : h_aff.linear =
        (rotEquiv (-μ)).trans (affEquivOf (Mδ δ) (vδ δ) (by linarith)).linear :=
      rfl
    rw [hl, toLinearMap_trans, LinearMap.det_comp,
      affEquivOf_linear_det, rotEquiv_det, mul_one]
  have hmul : h_aff.symm.linear.toLinearMap.det * h_aff.linear.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    have : h_aff.symm.linear.toLinearMap.comp h_aff.linear.toLinearMap = LinearMap.id := by
      ext p; simp
    rw [this, LinearMap.det_id]
  have habs : |h_aff.symm.linear.toLinearMap.det| * (Mδ δ).det = 1 := by
    have := congrArg abs hmul
    rwa [abs_mul, abs_one, hhdet, abs_of_pos (show 0 < (Mδ δ).det by linarith)] at this
  have hge := hmin h_aff.symm hKsub_g
  nlinarith [abs_nonneg h_aff.symm.linear.toLinearMap.det]

/-- Every open gap of `C_L` has half-width `β ≤ π / 3`. -/
private lemma gap_L_le_pi_div_three {L : Set Plane} (_hL : IsConvexBody L)
    (hsub : closedBall 0 1 ⊆ L)
    (hmax : ∀ g : Plane ≃ᵃ[ℝ] Plane, g '' closedBall 0 1 ⊆ L →
      |g.linear.toLinearMap.det| ≤ 1)
    {μ β : ℝ} (hβ : 0 < β) (hgap : ∀ t ∈ Ioo (-β) β, uvec (μ + t) ∈ interior L) :
    β ≤ π / 3 := by
  by_contra hgt; push Not at hgt
  let L' : Set Plane := rotEquiv (-μ) '' L
  have hL'sub : closedBall 0 1 ⊆ L' := by
    rw [← rotEquiv_ball (-μ)]; exact image_mono hsub
  have hL'int : ∀ p : Plane, p ∈ interior L' ↔ rotEquiv μ p ∈ interior L := by
    intro p
    let homeo := (rotEquiv (-μ)).toLinearMap.continuous_of_finiteDimensional
    have heq : interior L' = rotEquiv (-μ) '' interior L := by
      let h : Plane ≃ₜ Plane :=
        { toEquiv := (rotEquiv (-μ)).toEquiv
          continuous_toFun := (rotEquiv (-μ)).toLinearMap.continuous_of_finiteDimensional
          continuous_invFun := (rotEquiv (-μ)).symm.toLinearMap.continuous_of_finiteDimensional }
      exact (h.image_interior L).symm
    rw [heq]; simp only [mem_image]
    refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun hp => ⟨rotEquiv μ p, hp, ?_⟩⟩
    · have : q = rotEquiv μ p := by
        have := congrArg (rotEquiv μ) hqp
        rwa [← rotEquiv_symm μ, LinearEquiv.apply_symm_apply] at this
      rwa [← this]
    · rw [← rotEquiv_symm μ, LinearEquiv.symm_apply_apply]
  let c0 : ℝ := if β < π then cos β else -1
  have hc0_lt : c0 < 1 / 2 := by
    dsimp [c0]; split_ifs with h
    · rw [← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (le_of_lt h) hgt
    · norm_num
  have hc0_ge : -1 ≤ c0 := by
    dsimp [c0]; split_ifs with h
    · exact neg_one_le_cos β
    · norm_num
  have hx_le : ∀ p : Plane, ‖p‖ = 1 → p ∉ interior L' → p.ofLp 0 ≤ c0 := by
    intro p hp1 hni
    obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq p hp1 (-π)
    have hnotin : θ ∉ Ioo (-β) β := fun hmem =>
      hni ((hL'int p).mpr (by rw [← hθ, rotEquiv_uvec]; exact hgap θ hmem))
    have hx : p.ofLp 0 = cos θ := by rw [← hθ]; rfl
    rw [hx]; dsimp [c0]; split_ifs with h
    · have habs : β ≤ |θ| := by by_contra hlt; exact hnotin (abs_lt.mp (not_le.mp hlt))
      rw [← cos_abs]
      exact cos_le_cos_of_nonneg_of_le_pi (le_of_lt hβ) (abs_le.mpr ⟨by linarith, by linarith⟩) habs
    · have : θ = -π := by
        by_contra hne
        have hgt' : -π < θ := lt_of_le_of_ne hlo (Ne.symm hne)
        exact hnotin ⟨by linarith, by linarith⟩
      rw [this, cos_neg, cos_pi]
  let η : ℝ := if -1 < c0 then min (1 / 4) (-(2 * c0 - 1) * (c0 + 1) / 10) else 1 / 4
  have hη0 : 0 < η := by
    dsimp [η]; split_ifs with h
    · refine lt_min (by norm_num) ?_
      have : 0 < -(2 * c0 - 1) * (c0 + 1) := by nlinarith
      linarith
    · norm_num
  have hη_le : η ≤ 1 / 4 := by dsimp [η]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hpoly_neg : ∀ x ∈ Icc (-1 : ℝ) c0, (2 + 2 * η) * x ^ 2 + (1 + 3 * η) * x - 1 < 0 := by
    intro x ⟨hx1, hx2⟩
    have hf_left : (2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1 < 0 := by linarith
    have hf_right : (2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1 < 0 := by
      dsimp [η]; split_ifs with h
      · have hle : min (1 / 4) (-(2 * c0 - 1) * (c0 + 1) / 10) ≤
            -(2 * c0 - 1) * (c0 + 1) / 10 := min_le_right _ _
        have he0 : 0 ≤ min (1 / 4) (-(2 * c0 - 1) * (c0 + 1) / 10) := by
          have : 0 < -(2 * c0 - 1) * (c0 + 1) := by nlinarith
          exact le_min (by norm_num) (by linarith)
        have : 2 * c0 ^ 2 + 3 * c0 ≤ 5 := by nlinarith
        nlinarith
      · have : c0 = -1 := by linarith
        rw [this]; norm_num
    by_cases heq : c0 = -1
    · rwa [show x = -1 by linarith]
    · have hpos : 0 < c0 + 1 := by linarith [lt_of_le_of_ne hc0_ge (Ne.symm heq)]
      have hdiff : (2 + 2 * η) * x ^ 2 + (1 + 3 * η) * x - 1 ≤
          ((c0 - x) / (c0 + 1)) * ((2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1) +
          ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1) := by
        rw [← sub_nonpos]
        have hid : (2 + 2 * η) * x ^ 2 + (1 + 3 * η) * x - 1 -
            (((c0 - x) / (c0 + 1)) * ((2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1) +
            ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1)) =
            (2 + 2 * η) * (x + 1) * (x - c0) := by field_simp [ne_of_gt hpos]; ring
        rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
      have h1 : ((c0 - x) / (c0 + 1)) * ((2 + 2 * η) * (-1) ^ 2 + (1 + 3 * η) * (-1) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (le_of_lt hpos)) (le_of_lt hf_left)
      by_cases hx_eq : x = -1
      · rwa [hx_eq]
      · have h2 : ((x + 1) / (c0 + 1)) * ((2 + 2 * η) * c0 ^ 2 + (1 + 3 * η) * c0 - 1) < 0 :=
          mul_neg_of_pos_of_neg (div_pos (by linarith [lt_of_le_of_ne hx1 (Ne.symm hx_eq)]) hpos)
            hf_right
        linarith
  let Mδ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun δ => ![![1 + (1 + 2 * η) * δ, 0], ![0, 1 - δ]]
  let vδ : ℝ → Plane := fun δ => mk2 ((1 + 3 * η) * δ) 0
  let δmax : ℝ := min (1 / 2) (2 * η / (1 + 2 * η))
  have hδmax : 0 < δmax := lt_min (by norm_num) (by positivity)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < δmax ∧
      ∀ p ∈ closedBall (0 : Plane) 1, affMap (Mδ δ) (vδ δ) p ∈ L' := by
    by_contra hno; push Not at hno
    let δn : ℕ → ℝ := fun n => δmax / ((n : ℝ) + 2)
    have hδp : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
    have hpn : ∀ n : ℕ, ∃ p ∈ closedBall (0 : Plane) 1,
        affMap (Mδ (δn n)) (vδ (δn n)) p ∉ L' := fun n =>
      hno (δn n) (hδp n) (by
        dsimp [δn]; rw [div_lt_iff₀ (by positivity)]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    choose pn hpnB hpn_not using hpn
    obtain ⟨p₀, hp₀B, φ, hφmono, hφlim⟩ := (isCompact_closedBall (0 : Plane) 1).tendsto_subseq hpnB
    have hδlim : Tendsto (δn ∘ φ) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => δmax * ((n : ℝ) + 2)⁻¹) atTop (nhds (δmax * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_mul δmax
      simpa [δn, div_eq_mul_inv] using h1.comp hφmono.tendsto_atTop
    have haff_lim : Tendsto (fun k => affMap (Mδ (δn (φ k))) (vδ (δn (φ k))) (pn (φ k)))
        atTop (nhds p₀) := by
      have h0l := (continuous_ofLp 0).continuousAt.tendsto.comp hφlim
      have h1l := (continuous_ofLp 1).continuousAt.tendsto.comp hφlim
      have hx : Tendsto (fun k => (1 + (1 + 2 * η) * δn (φ k)) * (pn (φ k)).ofLp 0 +
          (1 + 3 * η) * δn (φ k)) atTop (nhds (p₀.ofLp 0)) := by
        simpa using (((hδlim.const_mul (1 + 2 * η)).const_add 1).mul h0l).add
          (hδlim.const_mul (1 + 3 * η))
      have hy : Tendsto (fun k => (1 - δn (φ k)) * (pn (φ k)).ofLp 1) atTop (nhds (p₀.ofLp 1)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hδlim).mul h1l
      have hmk := continuous_mk2.continuousAt.tendsto.comp (hx.prodMk_nhds hy)
      rw [mk2_eta p₀] at hmk
      refine hmk.congr (fun k => ?_)
      rw [affMap, matLin_apply]; ext i; fin_cases i <;> simp [Mδ, vδ]
    have hp₀_ni : p₀ ∉ interior L' := fun hint => by
      have hev := haff_lim.eventually (isOpen_interior.mem_nhds hint)
      rcases hev.exists with ⟨k, hk⟩
      exact hpn_not (φ k) (interior_subset hk)
    have hp₀_norm : ‖p₀‖ = 1 := by
      refine le_antisymm (by simpa [mem_closedBall, dist_zero_right] using hp₀B) ?_
      by_contra hlt; push Not at hlt
      exact hp₀_ni (interior_mono hL'sub
        (by simpa [interior_closedBall, mem_ball, dist_zero_right] using hlt))
    have hpn_gt : ∀ k, 1 < ‖affMap (Mδ (δn (φ k))) (vδ (δn (φ k))) (pn (φ k))‖ := fun k => by
      by_contra hle; push Not at hle
      exact hpn_not (φ k) (hL'sub (by simpa [mem_closedBall, dist_zero_right] using hle))
    have hexp2 : ∀ (δ : ℝ) (p : Plane), 0 < δ → ‖p‖ ≤ 1 →
        ‖affMap (Mδ δ) (vδ δ) p‖ ^ 2 ≤
          ‖p‖ ^ 2 + 2 * δ * ((1 + 2 * η) * p.ofLp 0 ^ 2 + (1 + 3 * η) * p.ofLp 0 - p.ofLp 1 ^ 2) +
          25 * δ ^ 2 := by
      intro δ p _ hp1
      have hsq : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 ≤ 1 := by
        rw [← norm_sq_eq]; nlinarith [norm_nonneg p]
      have hxp : |p.ofLp 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
      rcases abs_le.mp hxp with ⟨_, _⟩
      rw [affMap, matLin_apply, ← mk2_add, norm_sq_mk2]
      simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, zero_add]
      rw [norm_sq_eq]
      have hd1 : ((1 + 2 * η) * p.ofLp 0 + (1 + 3 * η)) ^ 2 ≤ 24 := by
        have habs : |(1 + 2 * η) * p.ofLp 0 + (1 + 3 * η)| ≤ 4 := by
          rw [abs_le]; constructor <;> nlinarith
        rcases abs_le.mp habs with ⟨_, _⟩; nlinarith
      nlinarith [sq_nonneg δ, sq_nonneg (p.ofLp 1)]
    have hc0 : Continuous (fun p : Plane => p.ofLp 0) :=
      continuous_ofLp 0
    have hc1 : Continuous (fun p : Plane => p.ofLp 1) :=
      continuous_ofLp 1
    have hlim0 := hc0.continuousAt.tendsto.comp hφlim
    have hlim1 := hc1.continuousAt.tendsto.comp hφlim
    have hslim := ((((hlim0.pow 2).const_mul (1 + 2 * η)).add
      (hlim0.const_mul (1 + 3 * η)) |>.sub (hlim1.pow 2)).const_mul 2).add (hδlim.const_mul 25)
    have hge0 : 0 ≤ 2 * ((1 + 2 * η) * p₀.ofLp 0 ^ 2 + (1 + 3 * η) * p₀.ofLp 0 - p₀.ofLp 1 ^ 2) :=
      ge_of_tendsto' (by simpa using hslim) (fun k => by
        have hp := hδp (φ k)
        have hpn1 : ‖pn (φ k)‖ ≤ 1 := by
          simpa [mem_closedBall, dist_zero_right] using hpnB (φ k)
        have hbd := hexp2 (δn (φ k)) (pn (φ k)) hp hpn1
        have hgt1 := hpn_gt k
        have hsq1 : ‖pn (φ k)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (pn (φ k))]
        exact le_of_lt ((mul_pos_iff_of_pos_left hp).mp (by nlinarith)))
    have hp₀_sq : p₀.ofLp 1 ^ 2 = 1 - p₀.ofLp 0 ^ 2 := by
      have := norm_sq_eq p₀; rw [hp₀_norm] at this; linarith
    have hneg := hpoly_neg (p₀.ofLp 0)
      ⟨by nlinarith [sq_nonneg (p₀.ofLp 1)], hx_le p₀ hp₀_norm hp₀_ni⟩
    rw [hp₀_sq] at hge0; linarith
  obtain ⟨δ, hδ0, hδlt, hδL'⟩ := hex_δ
  have hdgt : 1 < (Mδ δ).det := by
    have hlt : δ < 2 * η / (1 + 2 * η) := lt_of_lt_of_le hδlt (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at hlt
    rw [Matrix.det_fin_two]
    simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
  let g_aff : Plane ≃ᵃ[ℝ] Plane :=
    (affEquivOf (Mδ δ) (vδ δ) (by linarith)).trans (rotEquiv μ).toAffineEquiv
  have hgL : g_aff '' closedBall 0 1 ⊆ L := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hδL' w hw with ⟨q, hqL, hqeq⟩
    have hgw : g_aff w = rotEquiv μ (affMap (Mδ δ) (vδ δ) w) := by
      simp [g_aff, affEquivOf_apply]
    rw [hgw, ← hqeq, ← rotEquiv_symm μ, LinearEquiv.apply_symm_apply]; exact hqL
  have hgdet : g_aff.linear.toLinearMap.det = (Mδ δ).det := by
    change ((rotEquiv μ).toLinearMap.comp
      (affEquivOf (Mδ δ) (vδ δ) (by linarith)).linear.toLinearMap).det = _
    rw [LinearMap.det_comp, rotEquiv_det, one_mul, affEquivOf_linear_det]
  have hle := hmax g_aff hgL
  rw [hgdet, abs_of_pos (by linarith)] at hle; linarith

/-- If every open circular gap of `C_K` has half-width `≤ π / 3`, then `0 ∈ interior K`. -/
private lemma zero_mem_interior_of_gap {K : Set Plane} (hK : IsConvexBody K)
    (hgap_le : ∀ μ α : ℝ, 0 < α → (∀ t ∈ Ioo (-α) α, uvec (μ + t) ∉ K) → α ≤ π / 3) :
    (0 : Plane) ∈ interior K := by
  by_contra h0
  have hKne : K.Nonempty := hK.2.2.mono interior_subset
  have hqn : ∀ n : ℕ, ∃ q : Plane, ‖q‖ < 1 / ((n : ℝ) + 1) ∧ q ∉ K := fun n => by
    by_contra hall; push Not at hall
    exact h0 (mem_interior.mpr ⟨ball 0 (1 / ((n : ℝ) + 1)),
      fun q hq => hall q (by simpa [mem_ball, dist_zero_right] using hq),
      isOpen_ball, mem_ball_self (by positivity)⟩)
  choose qn hqn_norm hqn_not using hqn
  have hun : ∀ n : ℕ, ∃ u ∈ sphere (0 : Plane) 1, ∀ p ∈ K, ⟪u, p⟫ ≤ ‖qn n‖ := fun n => by
    obtain ⟨w, hwK, hwmin⟩ := hK.2.1.exists_isMinOn hKne
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    have hne : qn n - w ≠ 0 := sub_ne_zero.mpr (fun h => hqn_not n (h ▸ hwK))
    have hr : 0 < ‖qn n - w‖ := norm_pos_iff.mpr hne
    refine ⟨‖qn n - w‖⁻¹ • (qn n - w), ?_, fun p hp => ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hr)]
    · have hproj : 0 ≤ ⟪w - qn n, p - w⟫ := by
        by_contra hlt; push Not at hlt
        let a : ℝ := -⟪w - qn n, p - w⟫
        have ha : 0 < a := by dsimp [a]; linarith
        let t : ℝ := min (1 / 2) (a / (‖p - w‖ ^ 2 + 1))
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hmem : (1 - t) • w + t • p ∈ K :=
          hK.1 hwK hp (by linarith) (le_of_lt ht0) (by ring)
        have hge : ‖w - qn n‖ ≤ ‖((1 - t) • w + t • p) - qn n‖ := hwmin hmem
        have hsq : ‖w - qn n‖ ^ 2 ≤ ‖(w - qn n) + t • (p - w)‖ ^ 2 := by
          have heq : ((1 - t) • w + t • p) - qn n = (w - qn n) + t • (p - w) := by
            ext i; simp; ring
          rw [← heq]; nlinarith [norm_nonneg (w - qn n)]
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt ht0),
          real_inner_smul_right] at hsq
        have hlt_a : t * (‖p - w‖ ^ 2 + 1) ≤ a :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have hstep : t * ‖p - w‖ ^ 2 < 2 * a := by nlinarith [sq_nonneg ‖p - w‖]
        have : 0 ≤ t * (-2 * a + t * ‖p - w‖ ^ 2) := by dsimp [a]; nlinarith
        have := (mul_nonneg_iff_of_pos_left ht0).mp this
        linarith
      have hle1 : ⟪qn n - w, p⟫ ≤ ⟪qn n - w, qn n⟫ := by
        have hid : ⟪qn n - w, p⟫ - ⟪qn n - w, qn n⟫ =
            -⟪w - qn n, p - w⟫ - ‖qn n - w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]
          have : p - qn n = (p - w) - (qn n - w) := by abel
          rw [this, inner_sub_right, show w - qn n = -(qn n - w) by abel, inner_neg_left]; ring
        nlinarith [sq_nonneg ‖qn n - w‖]
      rw [real_inner_smul_left]
      have hcs : ⟪qn n - w, qn n⟫ ≤ ‖qn n - w‖ * ‖qn n‖ := real_inner_le_norm _ _
      calc ‖qn n - w‖⁻¹ * ⟪qn n - w, p⟫
          ≤ ‖qn n - w‖⁻¹ * (‖qn n - w‖ * ‖qn n‖) :=
            mul_le_mul_of_nonneg_left (hle1.trans hcs) (inv_nonneg.mpr (le_of_lt hr))
        _ = ‖qn n‖ := inv_mul_cancel_left₀ (ne_of_gt hr) _
  choose un hunS hun_le using hun
  obtain ⟨u, huS, φ, hφmono, hφlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq hunS
  have hK_le : ∀ p ∈ K, ⟪u, p⟫ ≤ 0 := fun p hp => by
    have hl : Tendsto (fun k => ⟪un (φ k), p⟫) atTop (nhds ⟪u, p⟫) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hφlim
    have hr : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 := h1.comp hφmono.tendsto_atTop
      exact h2.congr (fun k => (one_div _).symm)
    exact le_of_tendsto_of_tendsto' hl hr (fun k =>
      (hun_le (φ k) p hp).trans (le_of_lt (hqn_norm (φ k))))
  obtain ⟨μ, _, hμ⟩ := exists_uvec_eq u (by simpa using huS) 0
  have hno : ∀ t ∈ Ioo (-(π / 2)) (π / 2), uvec (μ + t) ∉ K := fun t ht hmem => by
    have hpos : 0 < ⟪u, uvec (μ + t)⟫ := by
      rw [← hμ, inner_uvec, show μ - (μ + t) = -t by ring, cos_neg]
      exact cos_pos_of_mem_Ioo ht
    linarith [hK_le _ hmem]
  have := hgap_le μ (π / 2) (by positivity) hno
  linarith [pi_pos]

/-- In the origin-symmetric case, every open gap of `C_K` has half-width `α ≤ π / 4`. -/
private lemma gap_K_le_pi_div_four {K : Set Plane} (hK : IsConvexBody K)
    (hKsym : IsOriginSymmetric K) (hsub : K ⊆ closedBall 0 1)
    (hmin : ∀ g : Plane ≃ₗ[ℝ] Plane, K ⊆ g '' closedBall 0 1 → 1 ≤ |g.toLinearMap.det|)
    {μ α : ℝ} (hα : 0 < α) (hgap : ∀ t ∈ Ioo (-α) α, uvec (μ + t) ∉ K) :
    α ≤ π / 4 := by
  by_contra hgt; push Not at hgt
  let K' : Set Plane := rotEquiv (-μ) '' K
  have hK'comp : IsCompact K' :=
    hK.2.1.image (rotEquiv (-μ)).toLinearMap.continuous_of_finiteDimensional
  have hK'sub : K' ⊆ closedBall 0 1 := by
    rintro _ ⟨p, hp, rfl⟩; simpa [mem_closedBall, dist_zero_right, norm_rotEquiv] using hsub hp
  let c0 : ℝ := if α < π / 2 then cos α ^ 2 else 0
  have hc0_lt : c0 < 1 / 2 := by
    dsimp [c0]; split_ifs with h
    · have hc : cos α < cos (π / 4) :=
        cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hgt
      have hnn : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, le_of_lt h⟩
      rw [cos_pi_div_four] at hc
      have : (√2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    · norm_num
  have hx2_le : ∀ p ∈ K', ‖p‖ = 1 → p.ofLp 0 ^ 2 ≤ c0 := by
    intro p hpK' hp1
    obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq p hp1 (-(π / 2))
    have hnotin : ∀ k : ℤ, θ + k * π ∉ Ioo (-α) α := by
      intro k hmem
      rcases hpK' with ⟨q, hqK, hqp⟩
      have hq : uvec (μ + θ) = q := by
        have := congrArg (rotEquiv μ) (hθ.trans hqp.symm)
        rwa [rotEquiv_uvec, ← rotEquiv_symm μ, LinearEquiv.apply_symm_apply] at this
      have hqk : uvec (μ + (θ + k * π)) ∈ K := by
        have hper : ∀ m : ℤ, ∀ a : ℝ, uvec a ∈ K → uvec (a + m * π) ∈ K := by
          intro m
          induction m using Int.induction_on with
          | zero => intro a ha; simpa using ha
          | succ r ih =>
            intro a ha
            have : a + ↑((r : ℤ) + 1) * π = (a + ↑(r : ℤ) * π) + π := by push_cast; ring
            rw [this, uvec_add_pi]; exact (hKsym _).mp (ih a ha)
          | pred r ih =>
            intro a ha
            have h3 : uvec (a + ↑(-(r : ℤ)) * π + π) ∈ K := by
              rw [uvec_add_pi]; exact (hKsym _).mp (ih a ha)
            have h4 := uvec_add_int_two_pi (a + ↑(-(r : ℤ)) * π + π) (-1)
            have heq : a + ↑((-(r : ℤ) - 1 : ℤ)) * π =
                (a + ↑(-(r : ℤ)) * π + π) + (-1 : ℤ) * (2 * π) := by push_cast; ring
            rwa [heq, h4]
        have := hper k (μ + θ) (hq.symm ▸ hqK)
        convert this using 2; ring
      exact hgap _ hmem hqk
    -- Reduce θ mod π to [-π/2, π/2]
    let ψ : ℝ := if θ ≤ π / 2 then θ else θ - π
    have hψ_bd : -(π / 2) ≤ ψ ∧ ψ ≤ π / 2 := by
      dsimp [ψ]; split_ifs with h <;> constructor <;> linarith
    have hψ_not : ψ ∉ Ioo (-α) α := by
      dsimp [ψ]; split_ifs
      · simpa using hnotin 0
      · simpa [sub_eq_add_neg] using hnotin (-1)
    have hcos_eq : p.ofLp 0 ^ 2 = cos ψ ^ 2 := by
      have hx : p.ofLp 0 = cos θ := by rw [← hθ]; rfl
      rw [hx]; dsimp [ψ]; split_ifs
      · rfl
      · rw [cos_sub_pi]; ring
    rw [hcos_eq]; dsimp [c0]; split_ifs with h
    · have habs : α ≤ |ψ| := by by_contra hlt; exact hψ_not (abs_lt.mp (not_le.mp hlt))
      have hle : cos |ψ| ≤ cos α :=
        cos_le_cos_of_nonneg_of_le_pi (le_of_lt hα) (by linarith [abs_le.mpr hψ_bd]) habs
      have hnn : 0 ≤ cos |ψ| :=
        cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg ψ], abs_le.mpr hψ_bd⟩
      rw [← cos_abs]; nlinarith
    · have : |ψ| = π / 2 := by
        have hle : |ψ| ≤ π / 2 := abs_le.mpr hψ_bd
        refine le_antisymm hle ?_
        by_contra hlt; exact hψ_not (abs_lt.mp (by linarith))
      rw [← cos_abs, this, cos_pi_div_two]; norm_num
  let c : ℝ := if 0 < c0 then (1 + (1 - c0) / c0) / 2 else 2
  have hc1 : 1 < c := by
    dsimp [c]; split_ifs with h
    · have : 1 < (1 - c0) / c0 := (one_lt_div h).mpr (by linarith)
      linarith
    · norm_num
  have hneg_all : ∀ p ∈ K', ‖p‖ = 1 → c * p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2 < 0 := by
    intro p hpK' hp1
    have hsq : p.ofLp 1 ^ 2 = 1 - p.ofLp 0 ^ 2 := by
      have := norm_sq_eq p; rw [hp1] at this; linarith
    have hx := hx2_le p hpK' hp1
    rw [hsq]; dsimp [c]; split_ifs with h
    · have hpos : 0 < (1 + (1 - c0) / c0) / 2 + 1 := by
        have : 0 < (1 - c0) / c0 := div_pos (by linarith) h
        linarith
      have hmul : ((1 + (1 - c0) / c0) / 2 + 1) * p.ofLp 0 ^ 2 ≤
          ((1 + (1 - c0) / c0) / 2 + 1) * c0 := mul_le_mul_of_nonneg_left hx (le_of_lt hpos)
      have hlt1 : ((1 + (1 - c0) / c0) / 2 + 1) * c0 < 1 := by
        have h2 : ((1 + (1 - c0) / c0) / 2 + 1) * c0 = (1 + 2 * c0) / 2 := by field_simp; ring
        linarith
      linarith
    · have : p.ofLp 0 ^ 2 = 0 := le_antisymm (hx.trans (le_of_not_gt h)) (sq_nonneg _)
      linarith
  let Mδ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun δ => ![![1 + c * δ, 0], ![0, 1 - δ]]
  let δmax : ℝ := min (1 / 2) ((c - 1) / c)
  have hδmax : 0 < δmax := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < δmax ∧ ∀ p ∈ K', ‖matLin (Mδ δ) p‖ ≤ 1 := by
    by_contra hno; push Not at hno
    let δn : ℕ → ℝ := fun n => δmax / ((n : ℝ) + 2)
    have hδp : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
    choose pn hpnK' hpn_gt using fun n =>
      hno (δn n) (hδp n) (by
        dsimp [δn]; rw [div_lt_iff₀ (by positivity)]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    obtain ⟨p₀, hp₀K', φ, hφmono, hφlim⟩ := hK'comp.tendsto_subseq hpnK'
    have hδlim : Tendsto (δn ∘ φ) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => δmax * ((n : ℝ) + 2)⁻¹) atTop (nhds (δmax * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_mul δmax
      simpa [δn, div_eq_mul_inv] using h1.comp hφmono.tendsto_atTop
    have hbd : ∀ (δ : ℝ) (p : Plane), ‖p‖ ≤ 1 →
        ‖matLin (Mδ δ) p‖ ^ 2 ≤
          ‖p‖ ^ 2 + 2 * δ * (c * p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2) + (c ^ 2 + 1) * δ ^ 2 := by
      intro δ p hp1
      have hsq : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 ≤ 1 := by
        rw [← norm_sq_eq]; nlinarith [norm_nonneg p]
      rw [matLin_apply, norm_sq_mk2, norm_sq_eq]
      simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, zero_add]
      have h02 : p.ofLp 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.ofLp 1)]
      have h12 : p.ofLp 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.ofLp 0)]
      nlinarith [mul_le_mul_of_nonneg_left h02 (mul_nonneg (sq_nonneg c) (sq_nonneg δ)),
        mul_le_mul_of_nonneg_left h12 (sq_nonneg δ)]
    have hc0' : Continuous (fun p : Plane => p.ofLp 0) :=
      continuous_ofLp 0
    have hc1' : Continuous (fun p : Plane => p.ofLp 1) :=
      continuous_ofLp 1
    have hlim0 := hc0'.continuousAt.tendsto.comp hφlim
    have hlim1 := hc1'.continuousAt.tendsto.comp hφlim
    have hp₀_norm : ‖p₀‖ = 1 := by
      refine le_antisymm (by simpa [mem_closedBall, dist_zero_right] using hK'sub hp₀K') ?_
      have hl := ((continuous_norm.pow 2).continuousAt.tendsto.comp hφlim).add
        (((hδlim.const_mul 2).mul (((hlim0.pow 2).const_mul c).sub (hlim1.pow 2))).add
          ((hδlim.pow 2).const_mul (c ^ 2 + 1)))
      have h1 : (1 : ℝ) ≤ ‖p₀‖ ^ 2 := ge_of_tendsto' (by simpa using hl) (fun k => by
        have := hbd (δn (φ k)) (pn (φ k))
          (by simpa [mem_closedBall, dist_zero_right] using hK'sub (hpnK' (φ k)))
        have := hpn_gt (φ k); nlinarith)
      nlinarith [norm_nonneg p₀]
    have hsl := ((((hlim0.pow 2).const_mul c).sub (hlim1.pow 2)).const_mul 2).add
      (hδlim.const_mul (c ^ 2 + 1))
    have hge0 : 0 ≤ 2 * (c * p₀.ofLp 0 ^ 2 - p₀.ofLp 1 ^ 2) :=
      ge_of_tendsto' (by simpa using hsl) (fun k => by
        have hp := hδp (φ k)
        have hp1 : ‖pn (φ k)‖ ≤ 1 := by
          simpa [mem_closedBall, dist_zero_right] using hK'sub (hpnK' (φ k))
        have h := hbd (δn (φ k)) (pn (φ k)) hp1
        have hgt1 := hpn_gt (φ k)
        have hsq1 : ‖pn (φ k)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (pn (φ k))]
        exact le_of_lt ((mul_pos_iff_of_pos_left hp).mp (by nlinarith)))
    linarith [hneg_all p₀ hp₀K' hp₀_norm]
  obtain ⟨δ, hδ0, hδlt, hδK'⟩ := hex_δ
  have hdgt : 1 < (Mδ δ).det := by
    have hlt : δ < (c - 1) / c := lt_of_lt_of_le hδlt (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at hlt
    rw [Matrix.det_fin_two]
    simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
  have hdne : (Mδ δ).det ≠ 0 := by linarith
  let h_lin : Plane ≃ₗ[ℝ] Plane := (rotEquiv (-μ)).trans (matEquiv (Mδ δ) hdne)
  have hKg : K ⊆ h_lin.symm '' closedBall 0 1 := fun p hp =>
    ⟨h_lin p, by
      rw [mem_closedBall, dist_zero_right]
      change ‖(matEquiv (Mδ δ) hdne).toLinearMap (rotEquiv (-μ) p)‖ ≤ 1
      rw [matEquiv_toLinearMap]; exact hδK' _ ⟨p, hp, rfl⟩, h_lin.symm_apply_apply p⟩
  have hhdet : h_lin.toLinearMap.det = (Mδ δ).det := by
    rw [toLinearMap_trans, LinearMap.det_comp, matEquiv_toLinearMap,
      matLin_det, rotEquiv_det, mul_one, Matrix.det_fin_two]
  have hmul : h_lin.symm.toLinearMap.det * h_lin.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    have : h_lin.symm.toLinearMap.comp h_lin.toLinearMap = LinearMap.id := by ext p; simp
    rw [this, LinearMap.det_id]
  have habs : |h_lin.symm.toLinearMap.det| * (Mδ δ).det = 1 := by
    have := congrArg abs hmul
    rwa [abs_mul, abs_one, hhdet, abs_of_pos (show 0 < (Mδ δ).det by linarith)] at this
  have hge := hmin h_lin.symm hKg
  nlinarith [abs_nonneg h_lin.symm.toLinearMap.det]

/-- In the origin-symmetric case, every open gap of `C_L` has half-width `β ≤ π / 4`. -/
private lemma gap_L_le_pi_div_four {L : Set Plane} (_hL : IsConvexBody L)
    (hLsym : IsOriginSymmetric L) (hsub : closedBall 0 1 ⊆ L)
    (hmax : ∀ g : Plane ≃ₗ[ℝ] Plane, g '' closedBall 0 1 ⊆ L → |g.toLinearMap.det| ≤ 1)
    {μ β : ℝ} (hβ : 0 < β) (hgap : ∀ t ∈ Ioo (-β) β, uvec (μ + t) ∈ interior L) :
    β ≤ π / 4 := by
  by_contra hgt; push Not at hgt
  let L' : Set Plane := rotEquiv (-μ) '' L
  have hL'sub : closedBall 0 1 ⊆ L' := by rw [← rotEquiv_ball (-μ)]; exact image_mono hsub
  have hL'int : ∀ p : Plane, p ∈ interior L' ↔ rotEquiv μ p ∈ interior L := by
    intro p
    let h : Plane ≃ₜ Plane :=
      { toEquiv := (rotEquiv (-μ)).toEquiv
        continuous_toFun := (rotEquiv (-μ)).toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := (rotEquiv (-μ)).symm.toLinearMap.continuous_of_finiteDimensional }
    rw [show interior L' = rotEquiv (-μ) '' interior L from (h.image_interior L).symm]
    simp only [mem_image]
    refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun hp => ⟨rotEquiv μ p, hp, ?_⟩⟩
    · have : q = rotEquiv μ p := by
        have := congrArg (rotEquiv μ) hqp
        rwa [← rotEquiv_symm μ, LinearEquiv.apply_symm_apply] at this
      rwa [← this]
    · rw [← rotEquiv_symm μ, LinearEquiv.symm_apply_apply]
  have hLint_neg : ∀ p : Plane, p ∈ interior L → -p ∈ interior L := by
    intro p hp
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    exact mem_interior.mpr ⟨ball (-p) r, fun q hq => by
      rw [mem_ball, dist_eq_norm] at hq
      have : -q ∈ ball p r := by
        rw [mem_ball, dist_eq_norm, show -q - p = -(q - -p) by abel, norm_neg]; exact hq
      simpa using (hLsym (-q)).mp (hb this), isOpen_ball, mem_ball_self hr⟩
  let c0 : ℝ := if β < π / 2 then cos β ^ 2 else 0
  have hc0_lt : c0 < 1 / 2 := by
    dsimp [c0]; split_ifs with h
    · have hc : cos β < cos (π / 4) :=
        cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hgt
      have hnn : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, le_of_lt h⟩
      rw [cos_pi_div_four] at hc
      have : (√2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    · norm_num
  have hx2_le : ∀ p : Plane, ‖p‖ = 1 → p ∉ interior L' → p.ofLp 0 ^ 2 ≤ c0 := by
    intro p hp1 hni
    obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq p hp1 (-(π / 2))
    let ψ : ℝ := if θ ≤ π / 2 then θ else θ - π
    have hψ_bd : -(π / 2) ≤ ψ ∧ ψ ≤ π / 2 := by
      dsimp [ψ]; split_ifs <;> constructor <;> linarith
    have hψ_not : ψ ∉ Ioo (-β) β := by
      intro hmem; apply hni; rw [hL'int, ← hθ, rotEquiv_uvec]
      dsimp [ψ] at hmem; split_ifs at hmem
      · exact hgap θ hmem
      · have : uvec (μ + θ) = -uvec (μ + (θ - π)) := by
          have := uvec_add_pi (μ + (θ - π))
          convert this using 2; ring
        rw [this]; exact hLint_neg _ (hgap _ hmem)
    have hx : p.ofLp 0 ^ 2 = cos ψ ^ 2 := by
      have : p.ofLp 0 = cos θ := by rw [← hθ]; rfl
      rw [this]; dsimp [ψ]; split_ifs <;> [rfl; (rw [cos_sub_pi]; ring)]
    rw [hx]; dsimp [c0]; split_ifs with h
    · have habs : β ≤ |ψ| := by by_contra hlt; exact hψ_not (abs_lt.mp (not_le.mp hlt))
      have hle : cos |ψ| ≤ cos β :=
        cos_le_cos_of_nonneg_of_le_pi (le_of_lt hβ) (by linarith [abs_le.mpr hψ_bd]) habs
      have hnn : 0 ≤ cos |ψ| :=
        cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg ψ], abs_le.mpr hψ_bd⟩
      rw [← cos_abs]; nlinarith
    · have : |ψ| = π / 2 := le_antisymm (abs_le.mpr hψ_bd)
        (by by_contra hlt; exact hψ_not (abs_lt.mp (by linarith)))
      rw [← cos_abs, this, cos_pi_div_two]; norm_num
  let c : ℝ := if 0 < c0 then (1 + (1 - c0) / c0) / 2 else 2
  have hc1 : 1 < c := by
    dsimp [c]; split_ifs with h
    · have : 1 < (1 - c0) / c0 := (one_lt_div h).mpr (by linarith)
      linarith
    · norm_num
  have hneg_all : ∀ p : Plane, ‖p‖ = 1 → p ∉ interior L' → c * p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2 < 0 := by
    intro p hp1 hni
    have hsq : p.ofLp 1 ^ 2 = 1 - p.ofLp 0 ^ 2 := by
      have := norm_sq_eq p; rw [hp1] at this; linarith
    have hx := hx2_le p hp1 hni
    rw [hsq]; dsimp [c]; split_ifs with h
    · have hpos : 0 < (1 + (1 - c0) / c0) / 2 + 1 := by
        have : 0 < (1 - c0) / c0 := div_pos (by linarith) h
        linarith
      have hmul := mul_le_mul_of_nonneg_left hx (le_of_lt hpos)
      have hval : (1 + (1 - c0) / c0) / 2 * c0 = 1 / 2 := by field_simp; ring
      linarith
    · have : p.ofLp 0 ^ 2 = 0 := le_antisymm (hx.trans (le_of_not_gt h)) (sq_nonneg _)
      linarith
  let Mδ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun δ => ![![1 + c * δ, 0], ![0, 1 - δ]]
  let δmax : ℝ := min (1 / 2) ((c - 1) / c)
  have hδmax : 0 < δmax := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < δmax ∧
      ∀ p ∈ closedBall (0 : Plane) 1, matLin (Mδ δ) p ∈ L' := by
    by_contra hno; push Not at hno
    let δn : ℕ → ℝ := fun n => δmax / ((n : ℝ) + 2)
    have hδp : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
    choose pn hpnB hpn_not using fun n =>
      hno (δn n) (hδp n) (by
        dsimp [δn]; rw [div_lt_iff₀ (by positivity)]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    obtain ⟨p₀, hp₀B, φ, hφmono, hφlim⟩ := (isCompact_closedBall (0 : Plane) 1).tendsto_subseq hpnB
    have hδlim : Tendsto (δn ∘ φ) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => δmax * ((n : ℝ) + 2)⁻¹) atTop (nhds (δmax * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_mul δmax
      simpa [δn, div_eq_mul_inv] using h1.comp hφmono.tendsto_atTop
    have hmlim : Tendsto (fun k => matLin (Mδ (δn (φ k))) (pn (φ k))) atTop (nhds p₀) := by
      have h0l := (continuous_ofLp 0).continuousAt.tendsto.comp hφlim
      have h1l := (continuous_ofLp 1).continuousAt.tendsto.comp hφlim
      have hx : Tendsto (fun k => (1 + c * δn (φ k)) * (pn (φ k)).ofLp 0)
          atTop (nhds (p₀.ofLp 0)) := by
        simpa using ((hδlim.const_mul c).const_add 1).mul h0l
      have hy : Tendsto (fun k => (1 - δn (φ k)) * (pn (φ k)).ofLp 1)
          atTop (nhds (p₀.ofLp 1)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hδlim).mul h1l
      have hmk := continuous_mk2.continuousAt.tendsto.comp (hx.prodMk_nhds hy)
      rw [mk2_eta p₀] at hmk
      refine hmk.congr (fun k => ?_)
      rw [matLin_apply]; ext i; fin_cases i <;> simp [Mδ]
    have hp₀_ni : p₀ ∉ interior L' := fun hint => by
      rcases (hmlim.eventually (isOpen_interior.mem_nhds hint)).exists with ⟨k, hk⟩
      exact hpn_not (φ k) (interior_subset hk)
    have hp₀_norm : ‖p₀‖ = 1 := le_antisymm
      (by simpa [mem_closedBall, dist_zero_right] using hp₀B)
      (by by_contra hlt; push Not at hlt
          exact hp₀_ni (interior_mono hL'sub
            (by simpa [interior_closedBall, mem_ball, dist_zero_right] using hlt)))
    have hpn_gt : ∀ k, 1 < ‖matLin (Mδ (δn (φ k))) (pn (φ k))‖ := fun k => by
      by_contra hle; push Not at hle
      exact hpn_not (φ k) (hL'sub (by simpa [mem_closedBall, dist_zero_right] using hle))
    have hbd : ∀ (δ : ℝ) (p : Plane), ‖p‖ ≤ 1 →
        ‖matLin (Mδ δ) p‖ ^ 2 ≤
          ‖p‖ ^ 2 + 2 * δ * (c * p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2) + (c ^ 2 + 1) * δ ^ 2 := by
      intro δ p hp1
      have : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 ≤ 1 := by rw [← norm_sq_eq]; nlinarith [norm_nonneg p]
      rw [matLin_apply, norm_sq_mk2, norm_sq_eq]
      simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, zero_add]
      have h02 : p.ofLp 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.ofLp 1)]
      have h12 : p.ofLp 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.ofLp 0)]
      nlinarith [mul_le_mul_of_nonneg_left h02 (mul_nonneg (sq_nonneg c) (sq_nonneg δ)),
        mul_le_mul_of_nonneg_left h12 (sq_nonneg δ)]
    have hc0' : Continuous (fun p : Plane => p.ofLp 0) :=
      continuous_ofLp 0
    have hc1' : Continuous (fun p : Plane => p.ofLp 1) :=
      continuous_ofLp 1
    have hsl := (((((hc0'.continuousAt.tendsto.comp hφlim).pow 2).const_mul c).sub
      ((hc1'.continuousAt.tendsto.comp hφlim).pow 2)).const_mul 2).add
      (hδlim.const_mul (c ^ 2 + 1))
    have hge0 : 0 ≤ 2 * (c * p₀.ofLp 0 ^ 2 - p₀.ofLp 1 ^ 2) :=
      ge_of_tendsto' (by simpa using hsl) (fun k => by
        have hp := hδp (φ k)
        have hp1 : ‖pn (φ k)‖ ≤ 1 := by
          simpa [mem_closedBall, dist_zero_right] using hpnB (φ k)
        have h := hbd (δn (φ k)) (pn (φ k)) hp1
        have hgt1 := hpn_gt k
        have hsq1 : ‖pn (φ k)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (pn (φ k))]
        exact le_of_lt ((mul_pos_iff_of_pos_left hp).mp (by nlinarith)))
    linarith [hneg_all p₀ hp₀_norm hp₀_ni]
  obtain ⟨δ, hδ0, hδlt, hδL'⟩ := hex_δ
  have hdgt : 1 < (Mδ δ).det := by
    have hlt : δ < (c - 1) / c := lt_of_lt_of_le hδlt (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at hlt
    rw [Matrix.det_fin_two]
    simp only [Mδ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
  have hdne : (Mδ δ).det ≠ 0 := by linarith
  let g_lin : Plane ≃ₗ[ℝ] Plane := (matEquiv (Mδ δ) hdne).trans (rotEquiv μ)
  have hgL : g_lin '' closedBall 0 1 ⊆ L := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : matLin (Mδ δ) w ∈ L' := hδL' w hw
    rcases h1 with ⟨q, hqL, hqeq⟩
    have hgw : g_lin w = rotEquiv μ (matLin (Mδ δ) w) := by
      change rotEquiv μ ((matEquiv (Mδ δ) hdne).toLinearMap w) = _; rw [matEquiv_toLinearMap]
    rw [hgw, ← hqeq, ← rotEquiv_symm μ, LinearEquiv.apply_symm_apply]; exact hqL
  have hgdet : g_lin.toLinearMap.det = (Mδ δ).det := by
    rw [toLinearMap_trans, LinearMap.det_comp, rotEquiv_det, one_mul,
      matEquiv_toLinearMap, matLin_det, Matrix.det_fin_two]
  have hle := hmax g_lin hgL
  rw [hgdet, abs_of_pos (by linarith)] at hle; linarith

/-! ### Section 5: Six-point circular alternation lemma -/

private lemma no_long_gap_nonempty {S : Set ℝ}
    (hgap : ∀ μ ρ : ℝ, 0 < ρ → (∀ t ∈ Ioo (-ρ) ρ, μ + t ∉ S) → ρ ≤ π / 3)
    {a b : ℝ} (hab : 2 * π / 3 < b - a) : (S ∩ Ioo a b).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  let μ := (a + b) / 2
  let ρ := (b - a) / 2
  have h := hgap μ ρ (by dsimp [ρ]; linarith [pi_pos]) (fun t ht hmem => by
    have : μ + t ∈ S ∩ Ioo a b := ⟨hmem, by dsimp [μ, ρ] at ht ⊢; linarith [ht.1],
      by dsimp [μ, ρ] at ht ⊢; linarith [ht.2]⟩
    rw [hempty] at this; exact this)
  dsimp [ρ] at h; linarith

private lemma endpoint_mem_of_exact_gap {S : Set ℝ} (hclosed : IsClosed S)
    (hgap : ∀ μ ρ : ℝ, 0 < ρ → (∀ t ∈ Ioo (-ρ) ρ, μ + t ∉ S) → ρ ≤ π / 3)
    (a : ℝ) (hempty : ∀ x ∈ Ioo a (a + 2 * π / 3), x ∉ S) :
    a + 2 * π / 3 ∈ S := by
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (a + 2 * π / 3) hnot
  rcases no_long_gap_nonempty hgap (a := a) (b := a + 2 * π / 3 + ε / 2) (by linarith) with
    ⟨x, hxS, hxa, hxb⟩
  rcases lt_or_ge x (a + 2 * π / 3) with hlt | hge
  · exact hempty x ⟨hxa, hlt⟩ hxS
  · apply hball _ hxS
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Given `2π/3`-gap-bounded closed `2π`-periodic contact sets `SK` (with open gap `(-α, α)`) and
`SL` (with open gap `(-β, β)`), there exists a rotation `r` and angles `ψ₁, φ₂` forming a strict
six-point alternation `β < ψ₁ < φ₂ < 2π + r - α < 2π - β < 2π + r + α < 2π + β`. -/
private lemma exists_six_alt_angles {SK SL : Set ℝ}
    (hKcl : IsClosed SK) (hLcl : IsClosed SL)
    (hKgap : ∀ μ ρ : ℝ, 0 < ρ → (∀ t ∈ Ioo (-ρ) ρ, μ + t ∉ SK) → ρ ≤ π / 3)
    (hLgap : ∀ μ ρ : ℝ, 0 < ρ → (∀ t ∈ Ioo (-ρ) ρ, μ + t ∉ SL) → ρ ≤ π / 3)
    {α β : ℝ} (hα0 : 0 < α) (hα : α ≤ π / 3) (hβ0 : 0 < β) (hβ : β ≤ π / 3) :
    ∃ r ψ₁ φ₂ : ℝ,
      ψ₁ - r ∈ SK ∧ φ₂ ∈ SL ∧
      β < ψ₁ ∧ ψ₁ < φ₂ ∧ φ₂ < 2 * π + r - α ∧
      2 * π + r - α < 2 * π - β ∧ 2 * π - β < 2 * π + r + α ∧ 2 * π + r + α < 2 * π + β := by
  let γ₀ : ℝ := min (2 * α) (2 * β)
  have hγ₀ : 0 < γ₀ := lt_min (by linarith) (by linarith)
  have hγ₀_le : γ₀ ≤ 2 * π / 3 := (min_le_left _ _).trans (by linarith)
  let Jhi : ℝ := 2 * π - β - 2 * α + γ₀
  have hJlen : 4 * π / 3 ≤ Jhi - β := by
    dsimp [Jhi, γ₀]
    rcases le_total (2 * α) (2 * β) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hKshift : ∀ r μ ρ : ℝ, 0 < ρ → (∀ t ∈ Ioo (-ρ) ρ, μ + t ∉ {x | x - r ∈ SK}) → ρ ≤ π / 3 :=
    fun r μ ρ hρ h => hKgap (μ - r) ρ hρ (fun t ht hm =>
      h t ht (by change μ + t - r ∈ SK; convert hm using 1; ring))
  by_cases hhi : (SL ∩ Ioo (β + 2 * π / 3) Jhi).Nonempty
  · rcases hhi with ⟨φ₂, hφ₂SL, hφ₂lo, hφ₂hi⟩
    let γ : ℝ := (γ₀ + max 0 (φ₂ - (2 * π - β - 2 * α))) / 2
    have hγ_pos : 0 < γ := by
      have : 0 ≤ max 0 (φ₂ - (2 * π - β - 2 * α)) := le_max_left _ _
      dsimp [γ]; linarith
    have hγ_lt : γ < γ₀ := by
      have : max 0 (φ₂ - (2 * π - β - 2 * α)) < γ₀ :=
        max_lt hγ₀ (by dsimp [Jhi] at hφ₂hi; linarith)
      dsimp [γ]; linarith
    have hφ₂_lt : φ₂ < 2 * π - β - 2 * α + γ := by
      have : φ₂ - (2 * π - β - 2 * α) ≤ max 0 (φ₂ - (2 * π - β - 2 * α)) := le_max_right _ _
      have : max 0 (φ₂ - (2 * π - β - 2 * α)) < γ₀ :=
        max_lt hγ₀ (by dsimp [Jhi] at hφ₂hi; linarith)
      dsimp [γ]; linarith
    let r : ℝ := -β + γ - α
    rcases no_long_gap_nonempty (hKshift r) (a := β) (b := φ₂) (by linarith) with
      ⟨ψ₁, hψ₁K, hψ₁lo, hψ₁hi⟩
    refine ⟨r, ψ₁, φ₂, hψ₁K, hφ₂SL, hψ₁lo, hψ₁hi, by dsimp [r]; linarith,
      by dsimp [r]; linarith [lt_of_lt_of_le hγ_lt (min_le_left _ _)],
      by dsimp [r]; linarith,
      by dsimp [r]; linarith [lt_of_lt_of_le hγ_lt (min_le_right _ _)]⟩
  · rw [not_nonempty_iff_eq_empty] at hhi
    have hempty_hi : ∀ x ∈ Ioo (β + 2 * π / 3) Jhi, x ∉ SL := fun x hx hm => by
      have : x ∈ SL ∩ Ioo (β + 2 * π / 3) Jhi := ⟨hm, hx⟩
      rw [hhi] at this; exact this
    have hJexact : Jhi = β + 4 * π / 3 := by
      refine le_antisymm ?_ (by linarith)
      by_contra hlt; push Not at hlt
      rcases no_long_gap_nonempty hLgap (a := β + 2 * π / 3) (b := Jhi) (by linarith) with
        ⟨x, hxS, hxI⟩
      exact hempty_hi x hxI hxS
    let φ₂ : ℝ := β + 2 * π / 3
    have hφ₂SL : φ₂ ∈ SL := by
      have hrev : IsClosed {y : ℝ | -y ∈ SL} := hLcl.preimage continuous_neg
      have hrev_gap : ∀ μ ρ : ℝ, 0 < ρ →
          (∀ t ∈ Ioo (-ρ) ρ, μ + t ∉ {y : ℝ | -y ∈ SL}) → ρ ≤ π / 3 :=
        fun μ ρ hρ h => hLgap (-μ) ρ hρ (fun t ht hm =>
          h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            (by change -(μ + -t) ∈ SL; convert hm using 1; ring))
      have hm := endpoint_mem_of_exact_gap hrev hrev_gap (-Jhi) (fun y hy hmy =>
        hempty_hi (-y) ⟨by linarith [hy.2, hJexact], by linarith [hy.1]⟩ hmy)
      change -(-Jhi + 2 * π / 3) ∈ SL at hm
      convert hm using 1; dsimp [φ₂]; linarith
    let γ₁ : ℝ := γ₀ / 2
    have hγ₁0 : 0 < γ₁ := half_pos hγ₀
    have hγ₁lt : γ₁ < γ₀ := half_lt_self hγ₀
    let r₁ : ℝ := -β + γ₁ - α
    by_cases hKne : ({x : ℝ | x - r₁ ∈ SK} ∩ Ioo β φ₂).Nonempty
    · rcases hKne with ⟨ψ₁, hψ₁K, hψ₁lo, hψ₁hi⟩
      refine ⟨r₁, ψ₁, φ₂, hψ₁K, hφ₂SL, hψ₁lo, hψ₁hi, ?_,
        by dsimp [r₁]; linarith [lt_of_lt_of_le hγ₁lt (min_le_left _ _)],
        by dsimp [r₁]; linarith,
        by dsimp [r₁]; linarith [lt_of_lt_of_le hγ₁lt (min_le_right _ _)]⟩
      dsimp [r₁, φ₂, γ₁]; dsimp [Jhi] at hJexact; linarith
    · rw [not_nonempty_iff_eq_empty] at hKne
      have hφ₂K : φ₂ - r₁ ∈ SK := endpoint_mem_of_exact_gap
        (hKcl.preimage (continuous_id.sub continuous_const)) (hKshift r₁) β
        (fun x hx hm => by
          have : x ∈ {x : ℝ | x - r₁ ∈ SK} ∩ Ioo β φ₂ := ⟨hm, hx⟩
          rw [hKne] at this; exact this)
      let γ₂ : ℝ := γ₁ / 2
      have hγ₂0 : 0 < γ₂ := half_pos hγ₁0
      have hγ₂lt : γ₂ < γ₀ := by dsimp [γ₂, γ₁]; linarith
      let r₂ : ℝ := -β + γ₂ - α
      let ψ₁ : ℝ := φ₂ - (γ₁ - γ₂)
      have hψ₁K : ψ₁ - r₂ ∈ SK := by
        convert hφ₂K using 1; dsimp [ψ₁, r₂, r₁]; ring
      refine ⟨r₂, ψ₁, φ₂, hψ₁K, hφ₂SL, ?_, ?_, ?_,
        by dsimp [r₂]; linarith [lt_of_lt_of_le hγ₂lt (min_le_left _ _)],
        by dsimp [r₂]; linarith,
        by dsimp [r₂]; linarith [lt_of_lt_of_le hγ₂lt (min_le_right _ _)]⟩
      · dsimp [ψ₁, φ₂, γ₂, γ₁]; linarith [pi_pos]
      · dsimp [ψ₁, γ₂, γ₁]; linarith
      · dsimp [r₂, φ₂, γ₂, γ₁]; dsimp [Jhi] at hJexact; linarith

/-! ### Section 6: Boundary-sliding affine perturbation (Part 1) -/

/-- The contact-pinning affine perturbation field `w_{τ, b, p₀}(p)`: vanishes at `p₀`, tilts the
chord normal to `uvec τ`, and controls `‖p + ε • w(p)‖² - 1` by `⟪uvec τ, p⟫ - b`. -/
private noncomputable def wField (p₀ : Plane) (τ b : ℝ) (p : Plane) : Plane :=
  let p' := rotEquiv (-τ) p
  let p₀' := rotEquiv (-τ) p₀
  rotEquiv τ (mk2 ((1 - ⟪p₀, p⟫) - b * (p'.ofLp 0 - p₀'.ofLp 0))
    (-b * (p'.ofLp 1 - p₀'.ofLp 1)))

private lemma wField_self {p₀ : Plane} (hp₀ : ‖p₀‖ = 1) (τ b : ℝ) :
    wField p₀ τ b p₀ = 0 := by
  have : ⟪p₀, p₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp₀, one_pow]
  simp only [wField, this, sub_self, mul_zero, mk2_zero_zero, map_zero]

private lemma inner_wField {p₀ : Plane} (τ b : ℝ) (p : Plane) :
    ⟪p, wField p₀ τ b p⟫ =
      (1 - ⟪p₀, p⟫) * (⟪uvec τ, p⟫ - b) + b * (1 - ‖p‖ ^ 2) := by
  have h1 : ⟪p, wField p₀ τ b p⟫ =
      ⟪rotEquiv (-τ) p, mk2 ((1 - ⟪p₀, p⟫) - b * ((rotEquiv (-τ) p).ofLp 0 -
        (rotEquiv (-τ) p₀).ofLp 0))
        (-b * ((rotEquiv (-τ) p).ofLp 1 - (rotEquiv (-τ) p₀).ofLp 1))⟫ := by
    have := inner_rotEquiv (-τ) p (wField p₀ τ b p)
    rw [← this]; congr 1
    simp only [wField]
    rw [← rotEquiv_symm τ, LinearEquiv.symm_apply_apply]
  have hip : ⟪p₀, p⟫ = (rotEquiv (-τ) p₀).ofLp 0 * (rotEquiv (-τ) p).ofLp 0 +
      (rotEquiv (-τ) p₀).ofLp 1 * (rotEquiv (-τ) p).ofLp 1 := by
    rw [← inner_rotEquiv (-τ) p₀ p, inner_eq]
  have hnp : ⟪uvec τ, p⟫ = (rotEquiv (-τ) p).ofLp 0 := by
    rw [← inner_rotEquiv (-τ) (uvec τ) p, rotEquiv_uvec, neg_add_cancel, uvec, cos_zero, sin_zero,
      inner_eq, mk2_zero, mk2_one]; ring
  have hnsq : ‖p‖ ^ 2 = (rotEquiv (-τ) p).ofLp 0 ^ 2 + (rotEquiv (-τ) p).ofLp 1 ^ 2 := by
    rw [← norm_rotEquiv (-τ) p, norm_sq_eq]
  rw [h1, inner_eq, mk2_zero, mk2_one, hip, hnp, hnsq]; ring

private lemma norm_wField_sq_le {p₀ : Plane} (hp₀ : ‖p₀‖ = 1) {τ b : ℝ} (hb : |b| ≤ 3)
    {p : Plane} (hp : ‖p‖ ≤ 1) :
    ‖wField p₀ τ b p‖ ^ 2 ≤ 32 * (1 - ⟪p₀, p⟫) := by
  set p' := rotEquiv (-τ) p
  set p₀' := rotEquiv (-τ) p₀
  have hnw : ‖wField p₀ τ b p‖ ^ 2 =
      ((1 - ⟪p₀, p⟫) - b * (p'.ofLp 0 - p₀'.ofLp 0)) ^ 2 +
      (-b * (p'.ofLp 1 - p₀'.ofLp 1)) ^ 2 := by
    simp only [wField, norm_rotEquiv, norm_sq_mk2]; rfl
  have hdiff : (p'.ofLp 0 - p₀'.ofLp 0) ^ 2 + (p'.ofLp 1 - p₀'.ofLp 1) ^ 2 =
      ‖p‖ ^ 2 + 1 - 2 * ⟪p₀, p⟫ := by
    have h1 : ‖p' - p₀'‖ ^ 2 = (p'.ofLp 0 - p₀'.ofLp 0) ^ 2 + (p'.ofLp 1 - p₀'.ofLp 1) ^ 2 := by
      rw [norm_sq_eq]; rfl
    rw [← h1, norm_sub_sq_real, norm_rotEquiv, norm_rotEquiv, hp₀,
      show ⟪p', p₀'⟫ = ⟪p₀', p'⟫ from real_inner_comm _ _, inner_rotEquiv]; ring
  have hip_le : ⟪p₀, p⟫ ≤ 1 :=
    (real_inner_le_norm p₀ p).trans (by rw [hp₀, one_mul]; exact hp)
  have hip_ge : -1 ≤ ⟪p₀, p⟫ := by
    have := abs_real_inner_le_norm p₀ p
    rw [hp₀, one_mul] at this
    exact (abs_le.mp (this.trans hp)).1
  have h1m : 0 ≤ 1 - ⟪p₀, p⟫ := by linarith
  have hdiff_le : (p'.ofLp 0 - p₀'.ofLp 0) ^ 2 + (p'.ofLp 1 - p₀'.ofLp 1) ^ 2 ≤
      2 * (1 - ⟪p₀, p⟫) := by
    have : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    linarith
  have hx_abs : |p'.ofLp 0 - p₀'.ofLp 0| ≤ 2 := by
    have : (p'.ofLp 0 - p₀'.ofLp 0) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (p'.ofLp 1 - p₀'.ofLp 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (p'.ofLp 0 - p₀'.ofLp 0)]
  have hcross : |b * (p'.ofLp 0 - p₀'.ofLp 0)| ≤ 6 := by
    rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg (p'.ofLp 0 - p₀'.ofLp 0)]
  rcases abs_le.mp hcross with ⟨hc1, hc2⟩
  have hb2 : b ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have hexp : ((1 - ⟪p₀, p⟫) - b * (p'.ofLp 0 - p₀'.ofLp 0)) ^ 2 +
      (-b * (p'.ofLp 1 - p₀'.ofLp 1)) ^ 2 =
      (1 - ⟪p₀, p⟫) ^ 2 - 2 * (1 - ⟪p₀, p⟫) * (b * (p'.ofLp 0 - p₀'.ofLp 0)) +
      b ^ 2 * ((p'.ofLp 0 - p₀'.ofLp 0) ^ 2 + (p'.ofLp 1 - p₀'.ofLp 1) ^ 2) := by ring
  rw [hnw, hexp]
  have hterm3 : b ^ 2 * ((p'.ofLp 0 - p₀'.ofLp 0) ^ 2 + (p'.ofLp 1 - p₀'.ofLp 1) ^ 2) ≤
      18 * (1 - ⟪p₀, p⟫) := by nlinarith [sq_nonneg b]
  nlinarith

private lemma norm_wField_le {p₀ : Plane} (hp₀ : ‖p₀‖ = 1) {τ b : ℝ} (hb : |b| ≤ 3)
    {p : Plane} (hp : ‖p‖ ≤ 1) : ‖wField p₀ τ b p‖ ≤ 8 := by
  have hsq := norm_wField_sq_le (τ := τ) hp₀ hb hp
  have hip : -1 ≤ ⟪p₀, p⟫ :=
    (abs_le.mp ((abs_real_inner_le_norm p₀ p).trans (by rwa [hp₀, one_mul]))).1
  have : ‖wField p₀ τ b p‖ ^ 2 ≤ 64 := by linarith
  nlinarith [norm_nonneg (wField p₀ τ b p)]

private lemma norm_wField_linear {p₀ : Plane} (hp₀ : ‖p₀‖ = 1) {τ b : ℝ} (hb : |b| ≤ 3)
    (z : Plane) : ‖wField p₀ τ b z‖ ≤ 10 * ‖z‖ + 10 := by
  simp only [wField, norm_rotEquiv]
  have h1 : |1 - ⟪p₀, z⟫| ≤ 1 + ‖z‖ := by
    have := abs_real_inner_le_norm p₀ z; rw [hp₀, one_mul] at this
    rw [abs_le] at this ⊢; constructor <;> linarith
  have h2 : ∀ i : Fin 2,
      |(rotEquiv (-τ) z).ofLp i - (rotEquiv (-τ) p₀).ofLp i| ≤ ‖z‖ + 1 := fun i => by
    have hns := norm_sub_le (rotEquiv (-τ) z) (rotEquiv (-τ) p₀)
    rw [norm_rotEquiv, norm_rotEquiv, hp₀] at hns
    have hnsq := norm_sq_eq (rotEquiv (-τ) z - rotEquiv (-τ) p₀)
    have hcsq : ((rotEquiv (-τ) z).ofLp i - (rotEquiv (-τ) p₀).ofLp i) ^ 2 ≤
        ‖rotEquiv (-τ) z - rotEquiv (-τ) p₀‖ ^ 2 := by
      fin_cases i
      · change ((rotEquiv (-τ) z - rotEquiv (-τ) p₀).ofLp 0) ^ 2 ≤ _
        nlinarith [sq_nonneg ((rotEquiv (-τ) z - rotEquiv (-τ) p₀).ofLp 1)]
      · change ((rotEquiv (-τ) z - rotEquiv (-τ) p₀).ofLp 1) ^ 2 ≤ _
        nlinarith [sq_nonneg ((rotEquiv (-τ) z - rotEquiv (-τ) p₀).ofLp 0)]
    rw [← sq_abs] at hcsq
    have hab : |(rotEquiv (-τ) z).ofLp i - (rotEquiv (-τ) p₀).ofLp i| ≤
        ‖rotEquiv (-τ) z - rotEquiv (-τ) p₀‖ := by
      nlinarith [abs_nonneg ((rotEquiv (-τ) z).ofLp i - (rotEquiv (-τ) p₀).ofLp i),
        norm_nonneg (rotEquiv (-τ) z - rotEquiv (-τ) p₀)]
    linarith
  set u0 : ℝ := (1 - ⟪p₀, z⟫) - b * ((rotEquiv (-τ) z).ofLp 0 - (rotEquiv (-τ) p₀).ofLp 0)
  set u1 : ℝ := -b * ((rotEquiv (-τ) z).ofLp 1 - (rotEquiv (-τ) p₀).ofLp 1)
  have ha : |u0| ≤ 4 * ‖z‖ + 4 := by
    have hm : |b * ((rotEquiv (-τ) z).ofLp 0 - (rotEquiv (-τ) p₀).ofLp 0)| ≤ 3 * (‖z‖ + 1) := by
      rw [abs_mul]; exact mul_le_mul hb (h2 0) (abs_nonneg _) (by norm_num)
    have hs := abs_sub (1 - ⟪p₀, z⟫) (b * ((rotEquiv (-τ) z).ofLp 0 - (rotEquiv (-τ) p₀).ofLp 0))
    linarith
  have hb' : |u1| ≤ 3 * ‖z‖ + 3 := by
    dsimp only [u1]; rw [abs_mul, abs_neg]
    have hm : |b| * |(rotEquiv (-τ) z).ofLp 1 - (rotEquiv (-τ) p₀).ofLp 1| ≤ 3 * (‖z‖ + 1) :=
      mul_le_mul hb (h2 1) (abs_nonneg _) (by norm_num)
    linarith
  have hsq : ‖mk2 u0 u1‖ ^ 2 ≤ (10 * ‖z‖ + 10) ^ 2 := by
    rw [norm_sq_mk2]
    have s1 : u0 ^ 2 ≤ (4 * ‖z‖ + 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have s2 : u1 ^ 2 ≤ (3 * ‖z‖ + 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
    nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg z, norm_nonneg (mk2 u0 u1)]

private lemma pert_norm_le_one {p₀ : Plane} (hp₀ : ‖p₀‖ = 1) {τ b ε : ℝ}
    (hb : |b| ≤ 3) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) {p : Plane} (hp : ‖p‖ ≤ 1)
    (hin : ⟪uvec τ, p⟫ ≤ b - 16 * ε) : ‖p + ε • wField p₀ τ b p‖ ≤ 1 := by
  have hsq : ‖p + ε • wField p₀ τ b p‖ ^ 2 ≤ 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt hε0),
      mul_pow, inner_wField]
    have hw := norm_wField_sq_le (τ := τ) hp₀ hb hp
    have hip : ⟪p₀, p⟫ ≤ 1 :=
      (real_inner_le_norm p₀ p).trans (by rw [hp₀, one_mul]; exact hp)
    have hpsq : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    have h12 : 0 ≤ 1 - 2 * ε * b := by nlinarith
    have hlin : ‖p‖ ^ 2 + 2 * (ε * ((1 - ⟪p₀, p⟫) * (⟪uvec τ, p⟫ - b) + b * (1 - ‖p‖ ^ 2))) +
        ε ^ 2 * ‖wField p₀ τ b p‖ ^ 2 ≤
        1 - (1 - 2 * ε * b) * (1 - ‖p‖ ^ 2) +
        2 * ε * (1 - ⟪p₀, p⟫) * (⟪uvec τ, p⟫ - b + 16 * ε) := by
      have : ε ^ 2 * ‖wField p₀ τ b p‖ ^ 2 ≤ ε ^ 2 * (32 * (1 - ⟪p₀, p⟫)) :=
        mul_le_mul_of_nonneg_left hw (sq_nonneg ε)
      linarith
    have hneg : 2 * ε * (1 - ⟪p₀, p⟫) * (⟪uvec τ, p⟫ - b + 16 * ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  nlinarith [norm_nonneg (p + ε • wField p₀ τ b p)]

private lemma pert_norm_gt_one {p₀ : Plane} (hp₀ : ‖p₀‖ = 1) {τ b ε : ℝ}
    (hε0 : 0 < ε) {p : Plane} (hp : ‖p‖ = 1) (hne : p ≠ p₀)
    (hgt : b < ⟪uvec τ, p⟫) : 1 < ‖p + ε • wField p₀ τ b p‖ := by
  have hip_lt : ⟪p₀, p⟫ < 1 := by
    have : 0 < ‖p - p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, hp, hp₀, show ⟪p, p₀⟫ = ⟪p₀, p⟫ from real_inner_comm _ _] at this
    linarith
  have hsq : 1 < ‖p + ε • wField p₀ τ b p‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt hε0),
      mul_pow, inner_wField, hp]
    have hpos : 0 < (1 - ⟪p₀, p⟫) * (⟪uvec τ, p⟫ - b) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (ε * ‖wField p₀ τ b p‖)]
  nlinarith [norm_nonneg (p + ε • wField p₀ τ b p)]

/-- Package `p ↦ rotEquiv r (p + ε • wField p₀ τ b p)` as a genuine `Plane ≃ᵃ[ℝ] Plane`. -/
private noncomputable def pertAffEquiv (p₀ : Plane) (r τ ε b : ℝ)
    (hp₀ : ‖p₀‖ = 1) (hb : |b| ≤ 3) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    Plane ≃ᵃ[ℝ] Plane := by
  let p₀' := rotEquiv (-τ) p₀
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 - ε * (p₀'.ofLp 0 + b), -ε * p₀'.ofLp 1], ![0, 1 - ε * b]]
  let v : Plane := mk2 (ε * (1 + b * p₀'.ofLp 0)) (ε * (b * p₀'.ofLp 1))
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero]
    have hc : |p₀'.ofLp 0| ≤ 1 := by
      have h1 : ‖p₀'‖ = 1 := by rw [norm_rotEquiv, hp₀]
      have h2 := norm_sq_eq p₀'; rw [h1] at h2
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    rcases abs_le.mp hc with ⟨_, _⟩
    rcases abs_le.mp hb with ⟨_, _⟩
    have f1 : 0 < 1 - ε * (p₀'.ofLp 0 + b) := by nlinarith
    have f2 : 0 < 1 - ε * b := by nlinarith
    exact ne_of_gt (mul_pos f1 f2)
  exact (rotEquiv (-τ)).toAffineEquiv.trans
    ((affEquivOf M v hdet).trans (rotEquiv (r + τ)).toAffineEquiv)

private lemma pertAffEquiv_apply (p₀ : Plane) (r τ ε b : ℝ)
    (hp₀ : ‖p₀‖ = 1) (hb : |b| ≤ 3) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (p : Plane) :
    pertAffEquiv p₀ r τ ε b hp₀ hb hε0 hε1 p =
      rotEquiv r (p + ε • wField p₀ τ b p) := by
  simp only [pertAffEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    affEquivOf_apply, affMap, wField]
  have hrot_add : ∀ q : Plane, rotEquiv (r + τ) q = rotEquiv r (rotEquiv τ q) := fun q => by
    rw [rotEquiv_apply, rotEquiv_apply, rotEquiv_apply, cos_add, sin_add]
    ext i; fin_cases i <;> simp <;> ring
  rw [hrot_add]; congr 1
  have hp_eq : p = rotEquiv τ (rotEquiv (-τ) p) := by
    rw [← rotEquiv_symm τ, LinearEquiv.apply_symm_apply]
  conv_rhs => arg 1; rw [hp_eq]
  rw [← map_smul, ← map_add]; congr 1
  have hip : ⟪p₀, p⟫ = (rotEquiv (-τ) p₀).ofLp 0 * (rotEquiv (-τ) p).ofLp 0 +
      (rotEquiv (-τ) p₀).ofLp 1 * (rotEquiv (-τ) p).ofLp 1 := by
    rw [← inner_rotEquiv (-τ) p₀ p, inner_eq]
  rw [hip, matLin_apply]
  ext i; fin_cases i <;> simp <;> ring

private lemma isClosed_inner_ge (c : ℝ) (u : Plane) : IsClosed {p : Plane | c ≤ ⟪u, p⟫} :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

private lemma isClosed_inner_sq_ge (c : ℝ) (u : Plane) : IsClosed {p : Plane | c ≤ ⟪u, p⟫ ^ 2} :=
  isClosed_le continuous_const ((continuous_const.inner continuous_id).pow 2)

private lemma isClosed_norm_sub_ge (c : ℝ) (q : Plane) : IsClosed {p : Plane | c ≤ ‖p - q‖} :=
  isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))

private lemma isClosed_norm_add_ge (c : ℝ) (q : Plane) : IsClosed {p : Plane | c ≤ ‖p + q‖} :=
  isClosed_le continuous_const (continuous_norm.comp (continuous_id.add continuous_const))

private noncomputable def rotHomeo (θ : ℝ) : Plane ≃ₜ Plane where
  toEquiv := (rotEquiv θ).toEquiv
  continuous_toFun := (rotEquiv θ).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (rotEquiv θ).symm.toLinearMap.continuous_of_finiteDimensional

private lemma rotEquiv_image_interior (θ : ℝ) (A : Set Plane) :
    interior (rotEquiv θ '' A) = rotEquiv θ '' interior A :=
  ((rotHomeo θ).image_interior A).symm

private lemma dir_near_of_close {q : Plane} {r θ₀ η δ c : ℝ}
    (hq1 : 1 ≤ ‖q‖) (hη0 : 0 < η) (hη_pi : η < π)
    (hd : ‖q - uvec (r + θ₀)‖ < δ + c) (hs : ‖q‖ - 1 ≤ c)
    (hsum : δ + 2 * c ≤ 2 * sin (η / 2)) :
    ∃ ψ ∈ Ioo (θ₀ + r - η) (θ₀ + r + η), q = ‖q‖ • uvec ψ := by
  have hqpos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hqpos
  have hunit : ‖‖q‖⁻¹ • q - uvec (θ₀ + r)‖ < 2 * sin (η / 2) := by
    rw [show θ₀ + r = r + θ₀ by ring,
      show ‖q‖⁻¹ • q - uvec (r + θ₀) =
        ‖q‖⁻¹ • (q - uvec (r + θ₀)) + (‖q‖⁻¹ - 1) • uvec (r + θ₀) by
        rw [smul_sub, sub_smul, one_smul]; abel]
    have hn := norm_add_le (‖q‖⁻¹ • (q - uvec (r + θ₀))) ((‖q‖⁻¹ - 1) • uvec (r + θ₀))
    have hinv1 : ‖q‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    rw [norm_smul, norm_smul, norm_uvec, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hqpos)),
      Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hn
    have h1 : ‖q‖⁻¹ * ‖q - uvec (r + θ₀)‖ ≤ ‖q - uvec (r + θ₀)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hinv1
    have h2 : 1 - ‖q‖⁻¹ ≤ ‖q‖ - 1 := by
      rw [show 1 - ‖q‖⁻¹ = (‖q‖ - 1) / ‖q‖ by field_simp [ne_of_gt hqpos]]
      exact div_le_self (by linarith) hq1
    linarith
  exact exists_polar_near hq_ne hη0 (le_of_lt hη_pi) hunit

private lemma continuous_wField_G (p₀ : Plane) (r τ ε : ℝ) :
    Continuous (fun bp : ℝ × Plane => rotEquiv r (bp.2 + ε • wField p₀ τ bp.1 bp.2)) := by
  have hrot : ∀ θ : ℝ, Continuous (rotEquiv θ) :=
    fun θ => (rotEquiv θ).toLinearMap.continuous_of_finiteDimensional
  have hrp : Continuous (fun bp : ℝ × Plane => rotEquiv (-τ) bp.2) :=
    (hrot (-τ)).comp continuous_snd
  have hw : Continuous (fun bp : ℝ × Plane => wField p₀ τ bp.1 bp.2) :=
    (hrot τ).comp (continuous_mk2.comp (Continuous.prodMk
      ((continuous_const.sub (continuous_const.inner continuous_snd)).sub
        (continuous_fst.mul (((continuous_ofLp 0).comp hrp).sub continuous_const)))
      (continuous_fst.neg.mul (((continuous_ofLp 1).comp hrp).sub continuous_const))))
  exact (hrot r).comp (continuous_snd.add ((continuous_const (y := ε)).smul hw))

private lemma pert_zero_mem_interior {K₀ : Set Plane} {g₀ : Plane ≃ᵃ[ℝ] Plane}
    {p₀ : Plane} {r τ ε b r₀ : ℝ} (hp₀ : ‖p₀‖ = 1) (hb : |b| ≤ 3)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hε_r₀ : 16 * ε < r₀)
    (hball0 : ball (0 : Plane) r₀ ⊆ interior K₀)
    (hg₀ : ∀ p : Plane, g₀ p = rotEquiv r (p + ε • wField p₀ τ b p)) :
    (0 : Plane) ∈ interior (g₀ '' K₀) := by
  have hint_z : g₀.symm 0 ∈ interior K₀ := by
    have h0eq : g₀.symm 0 + ε • wField p₀ τ b (g₀.symm 0) = 0 := by
      have := hg₀ (g₀.symm 0); rw [g₀.apply_symm_apply] at this
      exact (rotEquiv r).map_eq_zero_iff.mp this.symm
    have hzeq : ‖g₀.symm 0‖ = ε * ‖wField p₀ τ b (g₀.symm 0)‖ := by
      have hneg : g₀.symm 0 = -(ε • wField p₀ τ b (g₀.symm 0)) :=
        eq_neg_of_add_eq_zero_left h0eq
      conv_lhs => rw [hneg]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hε0)]
    have hz1 : ‖g₀.symm 0‖ ≤ 1 := by
      have hlin := norm_wField_linear (τ := τ) hp₀ hb (g₀.symm 0)
      have : ‖g₀.symm 0‖ ≤ (1 / 100) * (10 * ‖g₀.symm 0‖ + 10) := by
        nlinarith only [hzeq, hlin, hε0, hε1, norm_nonneg (g₀.symm 0)]
      linarith only [this]
    have hw := norm_wField_le (τ := τ) hp₀ hb hz1
    have hzn : ‖g₀.symm 0‖ < r₀ := by nlinarith only [hzeq, hw, hε0, hε_r₀]
    exact hball0 (by rwa [mem_ball, dist_zero_right])
  let h_homeo : Plane ≃ₜ Plane :=
    { toEquiv := g₀.toEquiv
      continuous_toFun := g₀.continuous_of_finiteDimensional
      continuous_invFun := g₀.symm.continuous_of_finiteDimensional }
  have hint_eq : interior (g₀ '' K₀) = g₀ '' interior K₀ := (h_homeo.image_interior K₀).symm
  rw [hint_eq]
  exact ⟨g₀.symm 0, hint_z, g₀.apply_symm_apply 0⟩

/-- Abstract boundary-sliding lemma: minimizing `b ∈ [b_lo, b_hi]` subject to `G b '' K₀ ⊆ L₀`
either reaches `b_lo` or stops at a boundary-contact witness `(b*, p) ∈ [b_lo, b_hi] × K₀` with
`G b* p ∉ interior L₀`, `1 ≤ ‖G b* p‖`, and any closed necessary condition `P b* p` for exit. -/
private lemma slide_contact {K₀ L₀ : Set Plane} {G : ℝ → Plane → Plane}
    {P : ℝ → Plane → Prop} {b_lo b_hi : ℝ}
    (hKcomp : IsCompact K₀) (hLcl : IsClosed L₀) (hLsub : closedBall 0 1 ⊆ L₀)
    (hcont : Continuous (fun bp : ℝ × Plane => G bp.1 bp.2))
    (hPcl : IsClosed {bp : ℝ × Plane | P bp.1 bp.2})
    (hPexit : ∀ b ∈ Icc b_lo b_hi, ∀ p ∈ K₀, G b p ∉ L₀ → P b p)
    (hle : b_lo ≤ b_hi) (hhi : ∀ p ∈ K₀, G b_hi p ∈ L₀) :
    ∃ bstar ∈ Icc b_lo b_hi, (∀ p ∈ K₀, G bstar p ∈ L₀) ∧
      (bstar = b_lo ∨
        ∃ p ∈ K₀, G bstar p ∉ interior L₀ ∧ 1 ≤ ‖G bstar p‖ ∧ P bstar p) := by
  let Bset : Set ℝ := {b ∈ Icc b_lo b_hi | ∀ p ∈ K₀, G b p ∈ L₀}
  have hBclosed : IsClosed Bset := by
    have : Bset = Icc b_lo b_hi ∩ ⋂ p ∈ K₀, {b : ℝ | G b p ∈ L₀} := by ext; simp [Bset]
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter (fun p _ =>
      hLcl.preimage (hcont.comp (Continuous.prodMk continuous_id continuous_const))))
  let bstar : ℝ := sInf Bset
  obtain ⟨⟨hblo_le, hbhi_ge⟩, hG_star⟩ : bstar ∈ Bset :=
    hBclosed.csInf_mem ⟨b_hi, ⟨hle, le_rfl⟩, hhi⟩ ⟨b_lo, fun _ h => h.1.1⟩
  refine ⟨bstar, ⟨hblo_le, hbhi_ge⟩, hG_star, ?_⟩
  rcases eq_or_lt_of_le hblo_le with heq | hgt
  · exact Or.inl heq.symm
  · right
    let bn : ℕ → ℝ := fun n => max b_lo (bstar - ((n : ℝ) + 2)⁻¹)
    have hbn_lt : ∀ n, bn n < bstar := fun n => max_lt hgt (sub_lt_self bstar (by positivity))
    have hbn_Icc : ∀ n, bn n ∈ Icc b_lo b_hi := fun n =>
      ⟨le_max_left _ _, (le_of_lt (hbn_lt n)).trans hbhi_ge⟩
    have hbn_not : ∀ n, ∃ p ∈ K₀, G (bn n) p ∉ L₀ := fun n => by
      by_contra hall; push Not at hall
      have hmem : bn n ∈ Bset := ⟨hbn_Icc n, hall⟩
      linarith [csInf_le ⟨b_lo, fun _ h => h.1.1⟩ hmem, hbn_lt n]
    choose pn hpnK hpn_not using hbn_not
    obtain ⟨p, hpK, φ, hφmono, hφlim⟩ := hKcomp.tendsto_subseq hpnK
    have hbn_lim : Tendsto (bn ∘ φ) atTop (nhds bstar) := by
      have h1 : Tendsto (fun n : ℕ => bstar - ((n : ℝ) + 2)⁻¹) atTop (nhds bstar) := by
        simpa using (tendsto_const_nhds (x := bstar)).sub (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      have h2 := (tendsto_const_nhds (x := b_lo)).max h1
      rw [max_eq_right (le_of_lt hgt)] at h2
      exact h2.comp hφmono.tendsto_atTop
    have hpair : Tendsto (fun k => (bn (φ k), pn (φ k))) atTop (nhds (bstar, p)) :=
      hbn_lim.prodMk_nhds hφlim
    have hGlim : Tendsto (fun k => G (bn (φ k)) (pn (φ k))) atTop (nhds (G bstar p)) :=
      hcont.continuousAt.tendsto.comp hpair
    have hni : G bstar p ∉ interior L₀ := fun hint => by
      rcases (hGlim.eventually (isOpen_interior.mem_nhds hint)).exists with ⟨k, hk⟩
      exact hpn_not (φ k) (interior_subset hk)
    have hge1 : 1 ≤ ‖G bstar p‖ := by
      by_contra hlt; push Not at hlt
      exact hni (interior_mono hLsub
        (by simpa [interior_closedBall, mem_ball, dist_zero_right] using hlt))
    have hP : P bstar p := hPcl.mem_of_tendsto hpair
      (Eventually.of_forall (fun k => hPexit _ (hbn_Icc (φ k)) _ (hpnK (φ k)) (hpn_not (φ k))))
    exact ⟨p, hpK, hni, hge1, hP⟩

private lemma general_unit_case {K L : Set Plane} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hKsub : K ⊆ closedBall 0 1) (hLsub : closedBall 0 1 ⊆ L)
    (hKne : K ≠ closedBall 0 1) (hLne : L ≠ closedBall 0 1)
    (hKmin : ∀ g : Plane ≃ᵃ[ℝ] Plane, K ⊆ g '' closedBall 0 1 →
      1 ≤ |g.linear.toLinearMap.det|)
    (hLmax : ∀ g : Plane ≃ᵃ[ℝ] Plane, g '' closedBall 0 1 ⊆ L →
      |g.linear.toLinearMap.det| ≤ 1) :
    ∃ e : Plane ≃ᵃ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L := by
  -- Extract gaps for K and L and center both at angle 0
  rcases contact_K_props hK hKsub hKne
      (fun g hg => hKmin g.toAffineEquiv (by simpa using hg))
    with ⟨hSKcl, hSKne, θK₀, hθK₀⟩
  rcases contact_L_props hL hLsub hLne
      (fun g hg => hLmax g.toAffineEquiv (by simpa using hg))
    with ⟨hSLcl, hSLne, θL₀, hθL₀⟩
  obtain ⟨μK, α, hα0, hKleft, hKright, hKgap0⟩ := extract_open_gap hSKcl
    (fun θ => by simp [uvec_add_two_pi]) hSKne hθK₀
  obtain ⟨μL, β, hβ0, hLleft, hLright, hLgap0⟩ := extract_open_gap hSLcl
    (fun θ => by simp [uvec_add_two_pi]) hSLne (fun h => h hθL₀)
  have hα : α ≤ π / 3 := gap_K_le_pi_div_three hK hKsub hKmin hα0 hKgap0
  have hβ : β ≤ π / 3 := gap_L_le_pi_div_three hL hLsub hLmax hβ0
    (fun t ht => of_not_not (hLgap0 t ht))
  -- Rotate K by -μK and L by -μL to obtain centered K₀ and L₀
  let K₀ : Set Plane := rotEquiv (-μK) '' K
  let L₀ : Set Plane := rotEquiv (-μL) '' L
  have hrot_homeo : ∀ θ : ℝ, Plane ≃ₜ Plane := fun θ =>
    { toEquiv := (rotEquiv θ).toEquiv
      continuous_toFun := (rotEquiv θ).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := (rotEquiv θ).symm.toLinearMap.continuous_of_finiteDimensional }
  have hrot_int : ∀ (θ : ℝ) (A : Set Plane),
      interior (rotEquiv θ '' A) = rotEquiv θ '' interior A := rotEquiv_image_interior
  have hK₀ : IsConvexBody K₀ :=
    ⟨hK.1.linear_image _, hK.2.1.image (rotEquiv (-μK)).toLinearMap.continuous_of_finiteDimensional,
      by rw [hrot_int (-μK) K]; exact hK.2.2.image _⟩
  have hL₀ : IsConvexBody L₀ :=
    ⟨hL.1.linear_image _, hL.2.1.image (rotEquiv (-μL)).toLinearMap.continuous_of_finiteDimensional,
      by rw [hrot_int (-μL) L]; exact hL.2.2.image _⟩
  have hK₀sub : K₀ ⊆ closedBall 0 1 := by
    rintro _ ⟨p, hp, rfl⟩; simpa [mem_closedBall, dist_zero_right, norm_rotEquiv] using hKsub hp
  have hL₀sub : closedBall 0 1 ⊆ L₀ := by rw [← rotEquiv_ball (-μL)]; exact image_mono hLsub
  have huK₀ : ∀ θ : ℝ, uvec θ ∈ K₀ ↔ uvec (μK + θ) ∈ K := by
    intro θ; simp only [K₀, mem_image]
    refine ⟨fun ⟨p, hp, hpe⟩ => ?_, fun h => ⟨uvec (μK + θ), h, ?_⟩⟩
    · have := congrArg (rotEquiv μK) hpe
      rw [← rotEquiv_symm μK, LinearEquiv.apply_symm_apply, rotEquiv_uvec] at this
      rwa [← this]
    · rw [rotEquiv_uvec]; congr 1; ring
  have huL₀ : ∀ θ : ℝ, uvec θ ∈ interior L₀ ↔ uvec (μL + θ) ∈ interior L := by
    intro θ
    rw [hrot_int (-μL) L]
    simp only [mem_image]
    refine ⟨fun ⟨p, hp, hpe⟩ => ?_, fun h => ⟨uvec (μL + θ), h, ?_⟩⟩
    · have := congrArg (rotEquiv μL) hpe
      rw [← rotEquiv_symm μL, LinearEquiv.apply_symm_apply, rotEquiv_uvec] at this
      rwa [← this]
    · rw [rotEquiv_uvec]; congr 1; ring
  have hK₀gap_all : ∀ μ ρ : ℝ, 0 < ρ →
      (∀ t ∈ Ioo (-ρ) ρ, uvec (μ + t) ∉ K₀) → ρ ≤ π / 3 := fun μ ρ hρ hg =>
    gap_K_le_pi_div_three (μ := μK + μ) hK hKsub hKmin hρ (fun t ht hm =>
      hg t ht ((huK₀ (μ + t)).mpr (by rwa [← add_assoc])))
  have hL₀gap_all : ∀ μ ρ : ℝ, 0 < ρ →
      (∀ t ∈ Ioo (-ρ) ρ, uvec (μ + t) ∈ interior L₀) → ρ ≤ π / 3 := fun μ ρ hρ hg =>
    gap_L_le_pi_div_three (μ := μL + μ) hL hLsub hLmax hρ (fun t ht => by
      have hm := (huL₀ (μ + t)).mp (hg t ht); rwa [add_assoc])
  have h0K₀ : (0 : Plane) ∈ interior K₀ := zero_mem_interior_of_gap hK₀ hK₀gap_all
  -- Apply the 6-point alternation lemma
  obtain ⟨r, ψ₁, φ₂, hψ₁K, hφ₂L, h12, h23, h34, h45, h56, h61⟩ :=
    exists_six_alt_angles (SK := {θ | uvec θ ∈ K₀}) (SL := {θ | uvec θ ∉ interior L₀})
      (hK₀.2.1.isClosed.preimage continuous_uvec)
      (isOpen_interior.isClosed_compl.preimage continuous_uvec)
      hK₀gap_all (fun μ ρ hρ hg => hL₀gap_all μ ρ hρ (fun t ht => of_not_not (hg t ht)))
      hα0 hα hβ0 hβ
  have hp_plus : uvec α ∈ K₀ := (huK₀ α).mpr hKright
  have hp_minus : uvec (-α) ∈ K₀ := (huK₀ (-α)).mpr (by simpa [sub_eq_add_neg] using hKleft)
  have hK₀_open : ∀ t ∈ Ioo (-α) α, uvec t ∉ K₀ :=
    fun t ht hm => hKgap0 t ht ((huK₀ t).mp hm)
  let p₀ : Plane := uvec (ψ₁ - r)
  have hp₀K : p₀ ∈ K₀ := hψ₁K
  have hp₀1 : ‖p₀‖ = 1 := norm_uvec _
  have hL1 : uvec β ∉ interior L₀ := fun h => hLright ((huL₀ β).mp h)
  have hL2 : uvec φ₂ ∉ interior L₀ := hφ₂L
  have hL3 : uvec (2 * π - β) ∉ interior L₀ := fun h => by
    have h1 : uvec (-β) = uvec (2 * π - β) := by
      have := uvec_add_two_pi (-β); convert this.symm using 2; ring
    exact hLleft ((huL₀ (-β)).mp (h1.symm ▸ h))
  have hψ₃_int : uvec (r + α) ∈ interior L₀ := by
    have hin : r + α ∈ Ioo (-β) β := ⟨by linarith, by linarith⟩
    exact (huL₀ (r + α)).mpr (of_not_not (hLgap0 (r + α) hin))
  -- Choose angular tolerance η > 0 small enough for strict separation and L₀-interior ball
  obtain ⟨ρL, hρL, hballL⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hψ₃_int)
  obtain ⟨r₀, hr₀, hball0⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0K₀)
  let η₁ : ℝ := min (min ((2 * π + r - α - φ₂) / 2) ((2 * π - β - (2 * π + r - α)) / 2))
    (min ((2 * π + r + α - (2 * π - β)) / 2) ((2 * π + β - (2 * π + r + α)) / 2))
  have hη₁ : 0 < η₁ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let η : ℝ := min (min η₁ (α / 2)) (min (ρL / 4) (π / 4))
  have hη0 : 0 < η := lt_min (lt_min hη₁ (half_pos hα0)) (lt_min (by positivity) (by positivity))
  have hη_le1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_α : η ≤ α / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_ρ : η ≤ ρL / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_pi : η ≤ π / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let sη : ℝ := sin (η / 2)
  have hsη : 0 < sη := sin_pos_of_pos_of_lt_pi (half_pos hη0) (by linarith)
  -- Choose tilt τ > 0 with cos(α + τ) - 2*τ > cos(α + sη/2) and τ small
  let δang : ℝ := min (η / 2) sη
  have hδang : 0 < δang := lt_min (half_pos hη0) hsη
  have hδang_η : δang ≤ η / 2 := min_le_left _ _
  have hδang_s : δang ≤ sη := min_le_right _ _
  have hcos_strict : cos (α + δang / 2) < cos α :=
    cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hα0)
      (by linarith [hδang_η, hη_α, hα, pi_pos]) (by linarith)
  have hτ_cont : ContinuousAt (fun t : ℝ => cos (α + t) - 2 * t) 0 := by fun_prop
  have hτ_ev := hτ_cont.eventually (isOpen_Ioi.mem_nhds
    (show cos (α + δang / 2) < cos (α + 0) - 2 * 0 by simpa using hcos_strict))
  obtain ⟨τ₀, hτ₀, hτ₀_prop⟩ := Metric.eventually_nhds_iff.mp hτ_ev
  let τ : ℝ := min (min (τ₀ / 2) (δang / 4)) (min (1 / 4) (α / 4))
  have hτ0 : 0 < τ := lt_min (lt_min (half_pos hτ₀) (by positivity))
    (lt_min (by norm_num) (by positivity))
  have hτ_cos : cos (α + δang / 2) < cos (α + τ) - 2 * τ :=
    hτ₀_prop (y := τ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
      have hτ_le : τ ≤ τ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith)
  have hτ_δ : τ ≤ δang / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_14 : τ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_α : τ ≤ α / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hcos_gap : cos (α + τ) < cos (α - τ) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  let b_hi : ℝ := (cos (α - τ) + cos (α + τ)) / 2
  let b_lo : ℝ := cos (α + τ) - τ
  have hblo_lt_bhi : b_lo < b_hi := by dsimp [b_lo, b_hi]; linarith
  have hba_bounds : ∀ b ∈ Icc b_lo b_hi, |b| ≤ 3 := fun b ⟨h1, h2⟩ => by
    rw [abs_le]
    have := neg_one_le_cos (α + τ); have := cos_le_one (α - τ); have := cos_le_one (α + τ)
    dsimp [b_lo, b_hi] at h1 h2; constructor <;> linarith
  -- Compactness bound on K₀ away from the two endpoints uvec α and uvec (-α)
  have hcomp_far : ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ p ∈ K₀, cos (α + τ) - 2 * τ ≤ ⟪uvec τ, p⟫ →
      δang ≤ ‖p - uvec α‖ → δang ≤ ‖p - uvec (-α)‖ → ‖p‖ ≤ 1 - σ₁ := by
    let F : Set Plane := {p ∈ K₀ | cos (α + τ) - 2 * τ ≤ ⟪uvec τ, p⟫ ∧
      δang ≤ ‖p - uvec α‖ ∧ δang ≤ ‖p - uvec (-α)‖}
    have hFcomp : IsCompact F := hK₀.2.1.inter_right
      ((isClosed_inner_ge (cos (α + τ) - 2 * τ) (uvec τ)).inter
        ((isClosed_norm_sub_ge δang (uvec α)).inter (isClosed_norm_sub_ge δang (uvec (-α)))))
    by_cases hFne : F.Nonempty
    · obtain ⟨pm, hpmF, hpm_max⟩ := hFcomp.exists_isMaxOn hFne continuous_norm.continuousOn
      have hlt1 : ‖pm‖ < 1 := by
        refine lt_of_le_of_ne (by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpmF.1)
          (fun h1 => ?_)
        obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq pm h1 (-α)
        rcases eq_or_lt_of_le hlo with heq | hgt
        · have : ‖pm - uvec (-α)‖ = 0 := by rw [← hθ, ← heq, sub_self, norm_zero]
          linarith [hpmF.2.2.2]
        · have hge_a : α ≤ θ := by
            by_contra hlt; exact hK₀_open θ ⟨hgt, not_le.mp hlt⟩ (hθ ▸ hpmF.1)
          rcases lt_or_ge θ (α + δang) with h1' | h1'
          · have := (norm_uvec_sub_le θ α).trans_lt
              (by rw [abs_of_nonneg (by linarith)]; linarith : |θ - α| < δang)
            rw [hθ] at this; linarith [hpmF.2.2.1]
          · have hgt2 : 2 * π - α - δang < θ := by
              by_contra hle2; push Not at hle2
              have hce : ⟪uvec τ, pm⟫ = cos (θ - τ) := by
                rw [← hθ, inner_uvec, ← cos_neg, neg_sub]
              have hcl : cos (θ - τ) ≤ cos (α + δang / 2) := by
                rcases le_total (θ - τ) π with hpi | hpi
                · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi (by linarith)
                · rw [show cos (θ - τ) = cos (2 * π - (θ - τ)) by
                    rw [← cos_neg (2 * π - (θ - τ)),
                    show -(2 * π - (θ - τ)) = θ - τ - 2 * π by ring, cos_sub_two_pi]]
                  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
              linarith [hpmF.2.1]
            have hue : uvec (-α) = uvec (2 * π - α) := by
              have := uvec_add_two_pi (-α); convert this.symm using 2; ring
            have := (norm_uvec_sub_le θ (2 * π - α)).trans_lt
              (by rw [abs_lt]; constructor <;> linarith : |θ - (2 * π - α)| < δang)
            rw [hθ, ← hue] at this; linarith [hpmF.2.2.2]
      exact ⟨1 - ‖pm‖, by linarith, fun p hp h1 h2 h3 => by
        have : ‖p‖ ≤ ‖pm‖ := hpm_max ⟨hp, h1, h2, h3⟩; linarith⟩
    · refine ⟨1 / 2, by norm_num, fun p hp h1 h2 h3 =>
        False.elim (hFne ⟨p, hp, h1, h2, h3⟩)⟩
  obtain ⟨σ₁, hσ₁, hfar⟩ := hcomp_far
  -- Second compactness bound for b_hi: any p ∈ K₀ with ⟪uvec τ, p⟫ ≥ (b_hi + cos(α+τ))/2 and
  -- ‖p - uvec α‖ ≥ 2*τ has ‖p‖ ≤ 1 - σ₂.
  let c_mid : ℝ := (b_hi + cos (α + τ)) / 2
  have hcmid_gt : cos (α + τ) < c_mid := by dsimp [c_mid, b_hi]; linarith
  have hcomp_hi : ∃ σ₂ : ℝ, 0 < σ₂ ∧ ∀ p ∈ K₀, c_mid ≤ ⟪uvec τ, p⟫ →
      2 * τ ≤ ‖p - uvec α‖ → ‖p‖ ≤ 1 - σ₂ := by
    let F : Set Plane := {p ∈ K₀ | c_mid ≤ ⟪uvec τ, p⟫ ∧ 2 * τ ≤ ‖p - uvec α‖}
    have hFcomp : IsCompact F := hK₀.2.1.inter_right
      ((isClosed_inner_ge c_mid (uvec τ)).inter (isClosed_norm_sub_ge (2 * τ) (uvec α)))
    by_cases hFne : F.Nonempty
    · obtain ⟨pm, hpmF, hpm_max⟩ := hFcomp.exists_isMaxOn hFne continuous_norm.continuousOn
      have hlt1 : ‖pm‖ < 1 := by
        refine lt_of_le_of_ne (by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpmF.1)
          (fun h1 => ?_)
        obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := exists_uvec_eq pm h1 (-α)
        have hce : ⟪uvec τ, pm⟫ = cos (θ - τ) := by
          rw [← hθ, inner_uvec, ← cos_neg, neg_sub]
        rcases eq_or_lt_of_le hlo with heq | hgt
        · rw [← heq, show -α - τ = -(α + τ) by ring, cos_neg] at hce
          linarith [hpmF.2.1]
        · have hge_a : α ≤ θ := by
            by_contra hlt; exact hK₀_open θ ⟨hgt, not_le.mp hlt⟩ (hθ ▸ hpmF.1)
          rcases lt_or_ge θ (α + 2 * τ) with hlt2 | hge2
          · have := (norm_uvec_sub_le θ α).trans_lt
              (by rw [abs_of_nonneg (by linarith)]; linarith : |θ - α| < 2 * τ)
            rw [hθ] at this; linarith [hpmF.2.2]
          · have hcl : cos (θ - τ) ≤ cos (α + τ) := by
              rcases le_total (θ - τ) π with hpi | hpi
              · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) hpi (by linarith)
              · rw [show cos (θ - τ) = cos (2 * π - (θ - τ)) by
                  rw [← cos_neg (2 * π - (θ - τ)),
                    show -(2 * π - (θ - τ)) = θ - τ - 2 * π by ring, cos_sub_two_pi]]
                exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
            linarith [hpmF.2.1]
      exact ⟨1 - ‖pm‖, by linarith, fun p hp h1 h2 => by
        have hle : ‖p‖ ≤ ‖pm‖ := hpm_max ⟨hp, h1, h2⟩; linarith only [hle]⟩
    · exact ⟨1 / 2, by norm_num, fun p hp h1 h2 => False.elim (hFne ⟨p, hp, h1, h2⟩)⟩
  obtain ⟨σ₂, hσ₂, hfar_hi⟩ := hcomp_hi
  -- Choose ε > 0 satisfying all smallness constraints simultaneously
  let ε : ℝ := min
    (min (1 / 200) (min (τ / 32) ((b_hi - c_mid) / 32)))
    (min (min (σ₁ / 16) (σ₂ / 16)) (min (sη / 32) (min (ρL / 32) (r₀ / 32))))
  have hε0 : 0 < ε := by
    have : 0 < b_hi - c_mid := by dsimp [c_mid, b_hi]; linarith
    refine lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε_100 : ε < 1 / 100 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hε_τ : 16 * ε < τ := by
    have : ε ≤ τ / 32 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hε_cmid : c_mid ≤ b_hi - 16 * ε := by
    have : ε ≤ (b_hi - c_mid) / 32 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hε_σ₁ : 8 * ε < σ₁ := by
    have : ε ≤ σ₁ / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hε_σ₂ : 8 * ε < σ₂ := by
    have : ε ≤ σ₂ / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hε_sη : 16 * ε < sη := by
    have h : ε ≤ sη / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h, hsη]
  have hε_ρ : 8 * ε < ρL / 2 := by
    have : ε ≤ ρL / 32 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hε_r₀ : 8 * ε < r₀ / 2 := by
    have : ε ≤ r₀ / 32 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  let G : ℝ → Plane → Plane := fun b p => rotEquiv r (p + ε • wField p₀ τ b p)
  -- Verify G b_hi '' K₀ ⊆ L₀
  have hG_hi : ∀ p ∈ K₀, G b_hi p ∈ L₀ := by
    intro p hpK
    have hp1 : ‖p‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpK
    have hb3 : |b_hi| ≤ 3 := hba_bounds b_hi ⟨le_of_lt hblo_lt_bhi, le_rfl⟩
    by_cases hin : ⟪uvec τ, p⟫ ≤ b_hi - 16 * ε
    · refine hL₀sub (by rw [mem_closedBall, dist_zero_right]; dsimp [G]; rw [norm_rotEquiv]
                        exact pert_norm_le_one hp₀1 hb3 hε0 hε_100 hp1 hin)
    · push Not at hin
      by_cases hnear : ‖p - uvec α‖ < 2 * τ
      · refine hballL ?_
        rw [mem_ball, dist_eq_norm]
        have hu : uvec (r + α) = rotEquiv r (uvec α) := (rotEquiv_uvec r α).symm
        dsimp [G]; rw [hu, ← map_sub, norm_rotEquiv, show p + ε • wField p₀ τ b_hi p - uvec α =
          (p - uvec α) + ε • wField p₀ τ b_hi p by abel]
        have hn := norm_add_le (p - uvec α) (ε • wField p₀ τ b_hi p)
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε0)] at hn
        have hw := norm_wField_le (τ := τ) hp₀1 hb3 hp1
        have h2τ : 2 * τ < ρL / 2 := by linarith only [hτ_δ, hδang_η, hη_ρ, hρL]
        nlinarith only [hn, hnear, hw, h2τ, hε0, hε_ρ]
      · push Not at hnear
        have hpn := hfar_hi p hpK (by linarith only [hin, hε_cmid]) hnear
        refine hL₀sub (by
          rw [mem_closedBall, dist_zero_right]; dsimp [G]; rw [norm_rotEquiv]
          have hn := norm_add_le p (ε • wField p₀ τ b_hi p)
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε0)] at hn
          have hw := norm_wField_le (τ := τ) hp₀1 hb3 hp1
          nlinarith only [hn, hpn, hw, hε0, hε_σ₂])
  -- Slide b down via `slide_contact`
  obtain ⟨bstar, ⟨hblo_le, hbhi_ge⟩, hG_star, hsl⟩ :=
    slide_contact (P := fun b p => b - 16 * ε ≤ ⟪uvec τ, p⟫)
      hK₀.2.1 hL₀.2.1.isClosed hL₀sub (continuous_wField_G p₀ r τ ε)
      (isClosed_le (continuous_fst.sub continuous_const) (continuous_const.inner continuous_snd))
      (fun b hb p hpK hnot => by
        by_contra hlt; push Not at hlt
        have hp1 : ‖p‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpK
        have hn1 := pert_norm_le_one hp₀1 (hba_bounds b hb) hε0 hε_100 hp1 (le_of_lt hlt)
        exact hnot (hL₀sub (by
          rw [mem_closedBall, dist_zero_right]; dsimp [G]; rwa [norm_rotEquiv])))
      (le_of_lt hblo_lt_bhi) hG_hi
  have hb3 : |bstar| ≤ 3 := hba_bounds bstar ⟨hblo_le, hbhi_ge⟩
  let g₀ : Plane ≃ᵃ[ℝ] Plane := pertAffEquiv p₀ r τ ε bstar hp₀1 hb3 hε0 hε_100
  have hg₀_eq : ∀ p : Plane, g₀ p = G bstar p :=
    pertAffEquiv_apply p₀ r τ ε bstar hp₀1 hb3 hε0 hε_100
  have hg₀_sub : g₀ '' K₀ ⊆ L₀ := by
    rintro _ ⟨p, hp, rfl⟩; rw [hg₀_eq]; exact hG_star p hp
  have h0_img : (0 : Plane) ∈ interior (g₀ '' K₀) :=
    pert_zero_mem_interior hp₀1 hb3 hε0 hε_100 (by linarith only [hε_r₀])
      (fun x hx => mem_interior.mpr ⟨ball 0 r₀, hball0, isOpen_ball, hx⟩) hg₀_eq
  -- Point 1: q₁ = g₀ p₀ = uvec ψ₁ with ‖q₁‖ = 1
  have hq1_mem : (1 : ℝ) • uvec ψ₁ ∈ g₀ '' K₀ := by
    refine ⟨p₀, hp₀K, ?_⟩
    rw [hg₀_eq]; simp only [G, wField_self hp₀1, smul_zero, add_zero, one_smul, p₀, rotEquiv_uvec]
    congr 1; ring
  have hdir_near : ∀ (p : Plane) (θ₀ : ℝ), ‖p‖ ≤ 1 → 1 ≤ ‖g₀ p‖ → ‖p - uvec θ₀‖ < δang →
      ∃ ψ ∈ Ioo (θ₀ + r - η) (θ₀ + r + η), g₀ p = ‖g₀ p‖ • uvec ψ := by
    intro p θ₀ hp1 hq1 hpnear
    have hw := norm_wField_le (τ := τ) hp₀1 hb3 hp1
    have hq_dist : ‖g₀ p - uvec (r + θ₀)‖ < δang + 8 * ε := by
      rw [hg₀_eq p, ← rotEquiv_uvec r θ₀, ← map_sub, norm_rotEquiv,
        show p + ε • wField p₀ τ bstar p - uvec θ₀ =
          (p - uvec θ₀) + ε • wField p₀ τ bstar p by abel]
      have hn := norm_add_le (p - uvec θ₀) (ε • wField p₀ τ bstar p)
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε0)] at hn
      nlinarith only [hn, hpnear, hw, hε0]
    have hq_sub1 : ‖g₀ p‖ - 1 ≤ 8 * ε := by
      rw [hg₀_eq p, norm_rotEquiv]
      have hn := norm_add_le p (ε • wField p₀ τ bstar p)
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε0)] at hn
      nlinarith only [hn, hp1, hw, hε0]
    exact dir_near_of_close hq1 hη0 (by linarith only [hη_pi, pi_pos]) hq_dist hq_sub1
      (show δang + 2 * (8 * ε) ≤ 2 * sη by linarith only [hδang_s, hε_sη])
  have huvec_ne_p₀ : ∀ θ : ℝ, ψ₁ < 2 * π + r + θ → 2 * π + r + θ < ψ₁ + 2 * π →
      uvec θ ≠ p₀ := fun θ hlo' hhi' heq => by
    have h1 : uvec (r + θ) = uvec ψ₁ := by
      have := congrArg (rotEquiv r) heq
      simpa only [p₀, rotEquiv_uvec, show r + (ψ₁ - r) = ψ₁ by ring] using this
    have h2 : uvec (2 * π + r + θ) = uvec ψ₁ := by
      calc uvec (2 * π + r + θ) = uvec ((r + θ) + 2 * π) := by congr 1; ring
        _ = uvec (r + θ) := uvec_add_two_pi _
        _ = uvec ψ₁ := h1
    have hsq := uvec_sub_norm_sq (2 * π + r + θ) ψ₁
    rw [h2, sub_self, norm_zero] at hsq
    have hpos := sin_pos_of_pos_of_lt_pi
      (show 0 < (2 * π + r + θ - ψ₁) / 2 by linarith only [hlo'])
      (show (2 * π + r + θ - ψ₁) / 2 < π by linarith only [hhi'])
    nlinarith only [hsq, hpos]
  -- Point 3: q₃ = g₀ (uvec α) with ‖q₃‖ > 1 and angle near 2π + r + α
  have hq3_gt : 1 < ‖g₀ (uvec α)‖ := by
    rw [hg₀_eq, norm_rotEquiv]
    refine pert_norm_gt_one hp₀1 hε0 (norm_uvec α)
      (huvec_ne_p₀ α (by linarith only [h23, h34, h45, h56]) (by linarith only [h12, h61])) ?_
    rw [inner_uvec, ← cos_neg, neg_sub]
    dsimp [b_hi] at hbhi_ge; linarith only [hbhi_ge, hcos_gap]
  obtain ⟨ψ₃₀, ⟨hψ₃lo, hψ₃hi⟩, hq3_eq⟩ := hdir_near (uvec α) α (le_of_eq (norm_uvec α))
    (le_of_lt hq3_gt) (by simp [hδang])
  let ψ₃ : ℝ := ψ₃₀ + 2 * π
  have hq3_mem : ‖g₀ (uvec α)‖ • uvec ψ₃ ∈ g₀ '' K₀ := by
    rw [show uvec ψ₃ = uvec ψ₃₀ from uvec_add_two_pi ψ₃₀, ← hq3_eq]
    exact ⟨uvec α, hp_plus, rfl⟩
  -- Point 2: find p₂ ∈ K₀ with 1 ≤ ‖g₀ p₂‖ and ‖p₂ - uvec (-α)‖ < δang
  have hex_p2 : ∃ p₂ ∈ K₀, 1 ≤ ‖g₀ p₂‖ ∧ ‖p₂ - uvec (-α)‖ < δang := by
    rcases hsl with heq_lo | ⟨p₂, hp₂K, hq2_ni, hq2_ge1, hge⟩
    · refine ⟨uvec (-α), hp_minus, ?_, by simp [hδang]⟩
      rw [hg₀_eq, norm_rotEquiv]
      refine le_of_lt (pert_norm_gt_one hp₀1 hε0 (norm_uvec (-α))
        (huvec_ne_p₀ (-α) (by linarith only [h23, h34])
          (by linarith only [h12, h45, h56, h61])) ?_)
      rw [inner_uvec, show τ - -α = α + τ by ring, heq_lo]; dsimp [b_lo]; linarith only [hτ0]
    · have hp1 : ‖p₂‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK₀sub hp₂K
      have hw := norm_wField_le (τ := τ) hp₀1 hb3 hp1
      have hp2_in : cos (α + τ) - 2 * τ ≤ ⟪uvec τ, p₂⟫ := by
        dsimp [b_lo] at hblo_le; linarith only [hge, hblo_le, hε_τ]
      have hp2_not_plus : δang ≤ ‖p₂ - uvec α‖ := by
        by_contra hlt; push Not at hlt
        refine hq2_ni (mem_interior.mpr ⟨ball (uvec (r + α)) ρL, hballL, isOpen_ball, ?_⟩)
        rw [mem_ball, dist_eq_norm]; dsimp [G]
        rw [← rotEquiv_uvec r α, ← map_sub, norm_rotEquiv,
          show p₂ + ε • wField p₀ τ bstar p₂ - uvec α =
            (p₂ - uvec α) + ε • wField p₀ τ bstar p₂ by abel]
        have hn := norm_add_le (p₂ - uvec α) (ε • wField p₀ τ bstar p₂)
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε0)] at hn
        have hd : δang < ρL / 2 := by linarith only [hδang_η, hη_ρ, hρL]
        nlinarith only [hn, hlt, hw, hd, hε0, hε_ρ]
      have hp2_minus : ‖p₂ - uvec (-α)‖ < δang := by
        by_contra hge'; push Not at hge'
        have hp2_norm := hfar p₂ hp₂K hp2_in hp2_not_plus hge'
        have hn := norm_add_le p₂ (ε • wField p₀ τ bstar p₂)
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε0)] at hn
        have hlt1 : ‖G bstar p₂‖ < 1 := by
          dsimp [G]; rw [norm_rotEquiv]; nlinarith only [hn, hp2_norm, hw, hε0, hε_σ₁]
        linarith only [hq2_ge1, hlt1]
      exact ⟨p₂, hp₂K, by rwa [hg₀_eq], hp2_minus⟩
  obtain ⟨p₂, hp₂K, hq2_ge1, hp2_minus⟩ := hex_p2
  obtain ⟨ψ₂₀, ⟨hψ₂lo, hψ₂hi⟩, hq2_eq⟩ := hdir_near p₂ (-α)
    (by simpa [mem_closedBall, dist_zero_right] using hK₀sub hp₂K) hq2_ge1 hp2_minus
  let ψ₂ : ℝ := ψ₂₀ + 2 * π
  have hq2_mem : ‖g₀ p₂‖ • uvec ψ₂ ∈ g₀ '' K₀ := by
    rw [show uvec ψ₂ = uvec ψ₂₀ from uvec_add_two_pi ψ₂₀, ← hq2_eq]
    exact ⟨p₂, hp₂K, rfl⟩
  -- Conclude HasNoEllipseBetween (g₀ '' K₀) L₀ via the 6-point obstruction
  have hη1a : η ≤ (2 * π + r - α - φ₂) / 2 :=
    hη_le1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη1b : η ≤ (2 * π - β - (2 * π + r - α)) / 2 :=
    hη_le1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη1c : η ≤ (2 * π + r + α - (2 * π - β)) / 2 :=
    hη_le1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1d : η ≤ (2 * π + β - (2 * π + r + α)) / 2 :=
    hη_le1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hno0 : HasNoEllipseBetween (g₀ '' K₀) L₀ :=
    hasNoEllipseBetween_of_six h0_img
      h12 h23 (by dsimp [ψ₂]; linarith) (by dsimp [ψ₂]; linarith)
      (by dsimp [ψ₃]; linarith) (by dsimp [ψ₃]; linarith)
      hL1 hL2 hL3 le_rfl hq2_ge1 hq3_gt hq1_mem hq2_mem hq3_mem
  -- Transport back from (K₀, L₀) to (K, L)
  let e : Plane ≃ᵃ[ℝ] Plane :=
    (rotEquiv (-μK)).toAffineEquiv.trans (g₀.trans (rotEquiv μL).toAffineEquiv)
  have he_img : e '' K = rotEquiv μL '' (g₀ '' K₀) := by
    dsimp only [e, K₀]; rw [image_image, image_image]; rfl
  refine ⟨e, ?_, ?_⟩
  · rw [he_img]
    rintro _ ⟨q, hq, rfl⟩
    rcases hg₀_sub hq with ⟨w, hwL, hwq⟩
    have : rotEquiv μL q = w := by
      rw [← hwq, ← rotEquiv_symm μL, LinearEquiv.apply_symm_apply]
    rwa [this]
  · rintro ⟨E, ⟨f, rfl⟩, hKE, hEL⟩
    refine hno0 ⟨rotEquiv (-μL) '' (f '' closedBall 0 1),
      ⟨f.trans (rotEquiv (-μL)).toAffineEquiv, by rw [image_image]; rfl⟩, ?_,
      image_mono hEL⟩
    rintro _ ⟨q, hq, rfl⟩
    have : rotEquiv μL (g₀ q) ∈ f '' closedBall 0 1 :=
      hKE (by rw [he_img]; exact ⟨g₀ q, ⟨q, hq, rfl⟩, rfl⟩)
    refine ⟨rotEquiv μL (g₀ q), this, ?_⟩
    rw [← rotEquiv_symm μL, LinearEquiv.symm_apply_apply]

/-! ### Section 7: Boundary-sliding linear perturbation (Part 2, origin-symmetric) -/

/-- The origin-symmetric linear perturbation `p ↦ (1 - ε b) p + ε ⟪uvec τ, p⟫ uvec τ`. -/
private noncomputable def linPert (τ ε b : ℝ) (p : Plane) : Plane :=
  (1 - ε * b) • p + (ε * ⟪uvec τ, p⟫) • uvec τ

private lemma linPert_norm_le_one {τ ε b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) {p : Plane} (hp : ‖p‖ ≤ 1)
    (hin : ⟪uvec τ, p⟫ ^ 2 ≤ b - 2 * ε) : ‖linPert τ ε b p‖ ≤ 1 := by
  have hsq : ‖linPert τ ε b p‖ ^ 2 ≤ 1 := by
    rw [linPert, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, norm_uvec, mul_one,
      show ⟪p, uvec τ⟫ = ⟪uvec τ, p⟫ from real_inner_comm _ _]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    have hpsq : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hip : ⟪uvec τ, p⟫ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      have h1 : |⟪uvec τ, p⟫| ≤ 1 :=
        (abs_real_inner_le_norm (uvec τ) p).trans (by rw [norm_uvec, one_mul]; exact hp)
      nlinarith [abs_nonneg ⟪uvec τ, p⟫]
    calc (1 - ε * b) ^ 2 * ‖p‖ ^ 2 +
          2 * ((1 - ε * b) * (ε * ⟪uvec τ, p⟫ * ⟪uvec τ, p⟫)) + ε ^ 2 * ⟪uvec τ, p⟫ ^ 2
        = 1 - (1 - ε * b) ^ 2 * (1 - ‖p‖ ^ 2) + 2 * ε * (⟪uvec τ, p⟫ ^ 2 - b) +
          ε ^ 2 * (b ^ 2 + (1 - 2 * b) * ⟪uvec τ, p⟫ ^ 2) := by ring
      _ ≤ 1 := by
          have ht1 : 0 ≤ (1 - ε * b) ^ 2 * (1 - ‖p‖ ^ 2) :=
            mul_nonneg (sq_nonneg _) hpsq
          have ht3 : b ^ 2 + (1 - 2 * b) * ⟪uvec τ, p⟫ ^ 2 ≤ 2 := by
            nlinarith [sq_nonneg ⟪uvec τ, p⟫]
          nlinarith [sq_nonneg ε]
  nlinarith [norm_nonneg (linPert τ ε b p)]

private lemma linPert_norm_gt_one {τ ε b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) {p : Plane} (hp : ‖p‖ = 1)
    (hgt : b < ⟪uvec τ, p⟫ ^ 2) : 1 < ‖linPert τ ε b p‖ := by
  have hsq : 1 < ‖linPert τ ε b p‖ ^ 2 := by
    rw [linPert, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, norm_uvec, mul_one,
      show ⟪p, uvec τ⟫ = ⟪uvec τ, p⟫ from real_inner_comm _ _, hp]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
    have hb2 : b ^ 2 ≤ b := by nlinarith
    have h1e : 0 < 1 - ε * b := by nlinarith
    have hdiff : (1 - ε * b) ^ 2 * 1 +
        2 * ((1 - ε * b) * (ε * ⟪uvec τ, p⟫ * ⟪uvec τ, p⟫)) +
        ε ^ 2 * ⟪uvec τ, p⟫ ^ 2 - 1 =
        2 * ε * (1 - ε * b) * (⟪uvec τ, p⟫ ^ 2 - b) +
        ε ^ 2 * (⟪uvec τ, p⟫ ^ 2 - b ^ 2) := by ring
    have h1p : 0 < 2 * ε * (1 - ε * b) * (⟪uvec τ, p⟫ ^ 2 - b) :=
      mul_pos (mul_pos (by linarith) h1e) (by linarith)
    have h2p : 0 ≤ ε ^ 2 * (⟪uvec τ, p⟫ ^ 2 - b ^ 2) :=
      mul_nonneg (sq_nonneg ε) (by linarith)
    linarith
  nlinarith [norm_nonneg (linPert τ ε b p)]

private lemma norm_linPert_sub {τ ε b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε0 : 0 < ε) {p : Plane} (hp : ‖p‖ ≤ 1) : ‖linPert τ ε b p - p‖ ≤ 2 * ε := by
  have heq : linPert τ ε b p - p = ε • (⟪uvec τ, p⟫ • uvec τ - b • p) := by
    simp only [linPert, sub_smul, one_smul, smul_sub, mul_smul]; abel
  rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt hε0)]
  have h1 := norm_sub_le (⟪uvec τ, p⟫ • uvec τ) (b • p)
  rw [norm_smul, norm_smul, norm_uvec, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hb0] at h1
  have h2 : |⟪uvec τ, p⟫| ≤ 1 :=
    (abs_real_inner_le_norm (uvec τ) p).trans (by rw [norm_uvec, one_mul]; exact hp)
  have hbp : b * ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p]
  nlinarith

private noncomputable def linPertEquiv (r τ ε b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 10) : Plane ≃ₗ[ℝ] Plane :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 + ε * (1 - b), 0], ![0, 1 - ε * b]]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero]
    exact mul_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  (rotEquiv (-τ)).trans ((matEquiv M hdet).trans (rotEquiv (r + τ)))

private lemma linPertEquiv_apply (r τ ε b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (p : Plane) :
    linPertEquiv r τ ε b hb0 hb1 hε0 hε1 p = rotEquiv r (linPert τ ε b p) := by
  have hadd : ∀ q : Plane, rotEquiv (r + τ) q = rotEquiv r (rotEquiv τ q) := fun q => by
    rw [rotEquiv_apply, rotEquiv_apply, rotEquiv_apply, cos_add, sin_add]
    ext i; fin_cases i <;> simp <;> ring
  change rotEquiv (r + τ) ((matEquiv _ _).toLinearMap (rotEquiv (-τ) p)) = _
  rw [matEquiv_toLinearMap, hadd]; congr 1
  have hp_eq : p = rotEquiv τ (rotEquiv (-τ) p) := by
    rw [← rotEquiv_symm τ, LinearEquiv.apply_symm_apply]
  have hu_eq : uvec τ = rotEquiv τ (mk2 1 0) := by
    rw [show mk2 1 0 = uvec 0 by simp [uvec], rotEquiv_uvec, add_zero]
  have hnp : ⟪uvec τ, p⟫ = (rotEquiv (-τ) p).ofLp 0 := by
    rw [← inner_rotEquiv (-τ) (uvec τ) p, rotEquiv_uvec, neg_add_cancel, uvec, cos_zero, sin_zero,
      inner_eq, mk2_zero, mk2_one]; ring
  have ht1 : (1 - ε * b) • p = rotEquiv τ ((1 - ε * b) • rotEquiv (-τ) p) := by
    rw [map_smul, ← hp_eq]
  have ht2 : (ε * ⟪uvec τ, p⟫) • uvec τ =
      rotEquiv τ ((ε * (rotEquiv (-τ) p).ofLp 0) • mk2 1 0) := by
    rw [map_smul, hnp, ← hu_eq]
  rw [linPert, ht1, ht2, ← map_add]; congr 1
  rw [matLin_apply]; ext i; fin_cases i <;> simp
  ring

private lemma continuous_linPert_G (r τ ε : ℝ) :
    Continuous (fun bp : ℝ × Plane => rotEquiv r (linPert τ ε bp.1 bp.2)) := by
  have hrot := (rotEquiv r).toLinearMap.continuous_of_finiteDimensional
  have hc1 : Continuous (fun bp : ℝ × Plane => (1 - ε * bp.1) • bp.2) :=
    ((continuous_const (y := (1 : ℝ))).sub ((continuous_const (y := ε)).mul continuous_fst)).smul
      continuous_snd
  have hc2 : Continuous (fun bp : ℝ × Plane => (ε * ⟪uvec τ, bp.2⟫) • uvec τ) :=
    ((continuous_const (y := ε)).mul
      ((continuous_const (y := uvec τ)).inner continuous_snd)).smul
      (continuous_const (y := uvec τ))
  exact hrot.comp (hc1.add hc2)

private lemma cos_sq_le_on_Icc {a θ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hθ : θ ∈ Icc a (π - a)) : cos θ ^ 2 ≤ cos a ^ 2 := by
  rcases le_total θ (π / 2) with hp | hp
  · have hle : cos θ ≤ cos a := cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) hθ.1
    have hnn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [ha0, ha1, hθ.1], hp⟩
    nlinarith
  · have hle : cos (π - θ) ≤ cos a :=
      cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) (by linarith [hθ.2])
    have hnn : 0 ≤ cos (π - θ) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hθ.2, ha0, ha1], by linarith⟩
    have hcs : cos (π - θ) ^ 2 = cos θ ^ 2 := by rw [cos_pi_sub]; ring
    nlinarith

private lemma symm_radial_slack {K₀ : Set Plane} {α δ τ : ℝ}
    (hKcomp : IsCompact K₀) (hKsym : IsOriginSymmetric K₀) (hKsub : K₀ ⊆ closedBall 0 1)
    (hopen : ∀ t ∈ Ioo (-α) α, uvec t ∉ K₀)
    (hα0 : 0 < α) (hδ0 : 0 < δ) (hτ0 : 0 < τ) (hτ_δ : τ ≤ δ / 4)
    (had : α + δ / 2 ≤ π / 2) (hτ_cos : cos (α + δ / 2) ^ 2 < cos (α + τ) ^ 2 - 2 * τ) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ p ∈ K₀, cos (α + τ) ^ 2 - 2 * τ ≤ ⟪uvec τ, p⟫ ^ 2 →
      δ ≤ ‖p - uvec α‖ → δ ≤ ‖p + uvec α‖ →
      δ ≤ ‖p - uvec (-α)‖ → δ ≤ ‖p + uvec (-α)‖ → ‖p‖ ≤ 1 - σ₁ := by
  let F : Set Plane := {p ∈ K₀ | cos (α + τ) ^ 2 - 2 * τ ≤ ⟪uvec τ, p⟫ ^ 2 ∧
    δ ≤ ‖p - uvec α‖ ∧ δ ≤ ‖p + uvec α‖ ∧ δ ≤ ‖p - uvec (-α)‖ ∧ δ ≤ ‖p + uvec (-α)‖}
  have hFc : IsCompact F := hKcomp.inter_right
    ((isClosed_inner_sq_ge (cos (α + τ) ^ 2 - 2 * τ) (uvec τ)).inter
      ((isClosed_norm_sub_ge δ (uvec α)).inter
        ((isClosed_norm_add_ge δ (uvec α)).inter
          ((isClosed_norm_sub_ge δ (uvec (-α))).inter
            (isClosed_norm_add_ge δ (uvec (-α)))))))
  by_cases hne : F.Nonempty
  · obtain ⟨pm, hpmF, hpm_max⟩ := hFc.exists_isMaxOn hne continuous_norm.continuousOn
    have hlt1 : ‖pm‖ < 1 := by
      refine lt_of_le_of_ne (by simpa [mem_closedBall, dist_zero_right] using hKsub hpmF.1)
        (fun h1 => ?_)
      obtain ⟨θ₀, ⟨hlo, hhi⟩, hθ₀⟩ := exists_uvec_eq pm h1 (-α)
      let ψ : ℝ := if θ₀ < π - α then θ₀ else θ₀ - π
      have hψ_bd : -α ≤ ψ ∧ ψ < π - α := by
        dsimp [ψ]; split_ifs <;> constructor <;> linarith
      have huψ_mem : uvec ψ ∈ K₀ := by
        dsimp [ψ]; split_ifs
        · exact hθ₀ ▸ hpmF.1
        · have he : uvec θ₀ = -uvec (θ₀ - π) := by
            have := uvec_add_pi (θ₀ - π); convert this using 2; ring
          exact (hKsym _).mpr (by rw [← he, hθ₀]; exact hpmF.1)
      have hpm_pm : pm = uvec ψ ∨ pm = -uvec ψ := by
        dsimp [ψ]; split_ifs
        · exact Or.inl hθ₀.symm
        · right; rw [← hθ₀, ← uvec_add_pi (θ₀ - π)]; congr 1; ring
      have hcsq_eq : ⟪uvec τ, pm⟫ ^ 2 = cos (ψ - τ) ^ 2 := by
        rcases hpm_pm with he | he
        · rw [he, inner_uvec, ← cos_neg, neg_sub]
        · rw [he, inner_neg_right, inner_uvec, ← cos_neg, neg_sub]; ring
      rcases eq_or_lt_of_le hψ_bd.1 with heq | hgt
      · rcases hpm_pm with he | he
        · have h0 : ‖pm - uvec (-α)‖ = 0 := by rw [he, ← heq, sub_self, norm_zero]
          linarith only [h0, hpmF.2.2.2.2.1, hδ0]
        · have h0 : ‖pm + uvec (-α)‖ = 0 := by rw [he, ← heq, neg_add_cancel, norm_zero]
          linarith only [h0, hpmF.2.2.2.2.2, hδ0]
      · have hge_a : α ≤ ψ := by by_contra hl; exact hopen ψ ⟨hgt, not_le.mp hl⟩ huψ_mem
        rcases lt_or_ge ψ (α + δ) with h1' | h1'
        · have hd : ‖uvec ψ - uvec α‖ < δ :=
            (norm_uvec_sub_le ψ α).trans_lt (by rw [abs_of_nonneg (by linarith)]; linarith)
          rcases hpm_pm with he | he
          · rw [← he] at hd; linarith only [hd, hpmF.2.2.1]
          · have heq : ‖pm + uvec α‖ = ‖uvec ψ - uvec α‖ := by
              rw [he, show -uvec ψ + uvec α = -(uvec ψ - uvec α) by abel, norm_neg]
            linarith only [heq, hd, hpmF.2.2.2.1]
        · rcases le_or_gt ψ (π - α - δ) with h2' | h2'
          · have hb := cos_sq_le_on_Icc (a := α + δ / 2) (θ := ψ - τ)
              (by linarith) had ⟨by linarith, by linarith⟩
            linarith only [hb, hcsq_eq, hpmF.2.1, hτ_cos]
          · have hue : uvec (π - α) = -uvec (-α) := by
              have := uvec_add_pi (-α); convert this using 2; ring
            have hd : ‖uvec ψ + uvec (-α)‖ < δ := by
              rw [show uvec ψ + uvec (-α) = uvec ψ - uvec (π - α) by rw [hue]; abel]
              exact (norm_uvec_sub_le ψ (π - α)).trans_lt
                (by rw [abs_lt]; constructor <;> linarith)
            rcases hpm_pm with he | he
            · rw [← he] at hd; linarith only [hd, hpmF.2.2.2.2.2]
            · have heq : ‖pm - uvec (-α)‖ = ‖uvec ψ + uvec (-α)‖ := by
                rw [he, show -uvec ψ - uvec (-α) = -(uvec ψ + uvec (-α)) by abel, norm_neg]
              linarith only [heq, hd, hpmF.2.2.2.2.1]
    exact ⟨1 - ‖pm‖, by linarith, fun p hp h1 h2 h3 h4 h5 => by
      have hle : ‖p‖ ≤ ‖pm‖ := hpm_max ⟨hp, h1, h2, h3, h4, h5⟩; linarith only [hle]⟩
  · exact ⟨1 / 2, by norm_num, fun p hp h1 h2 h3 h4 h5 =>
      False.elim (hne ⟨p, hp, h1, h2, h3, h4, h5⟩)⟩

private lemma symm_unit_case {K L : Set Plane} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hKsym : IsOriginSymmetric K) (hLsym : IsOriginSymmetric L)
    (hKsub : K ⊆ closedBall 0 1) (hLsub : closedBall 0 1 ⊆ L)
    (hKne : K ≠ closedBall 0 1) (hLne : L ≠ closedBall 0 1)
    (hKmin : ∀ g : Plane ≃ₗ[ℝ] Plane, K ⊆ g '' closedBall 0 1 → 1 ≤ |g.toLinearMap.det|)
    (hLmax : ∀ g : Plane ≃ₗ[ℝ] Plane, g '' closedBall 0 1 ⊆ L → |g.toLinearMap.det| ≤ 1) :
    ∃ e : Plane ≃ₗ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L := by
  rcases contact_K_props hK hKsub hKne hKmin with ⟨hSKcl, hSKne, θK₀, hθK₀⟩
  rcases contact_L_props hL hLsub hLne hLmax with ⟨hSLcl, hSLne, θL₀, hθL₀⟩
  obtain ⟨μK, α, hα0, hKleft, hKright, hKgap0⟩ := extract_open_gap hSKcl
    (fun θ => by simp [uvec_add_two_pi]) hSKne hθK₀
  obtain ⟨μL, β, hβ0, hLleft, hLright, hLgap0⟩ := extract_open_gap hSLcl
    (fun θ => by simp [uvec_add_two_pi]) hSLne (fun h => h hθL₀)
  have hα : α ≤ π / 4 := gap_K_le_pi_div_four hK hKsym hKsub hKmin hα0 hKgap0
  have hβ : β ≤ π / 4 := gap_L_le_pi_div_four hL hLsym hLsub hLmax hβ0
    (fun t ht => of_not_not (hLgap0 t ht))
  let hrot_homeo : ∀ θ : ℝ, Plane ≃ₜ Plane := fun θ =>
    { toEquiv := (rotEquiv θ).toEquiv
      continuous_toFun := (rotEquiv θ).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := (rotEquiv θ).symm.toLinearMap.continuous_of_finiteDimensional }
  let K₀ : Set Plane := rotEquiv (-μK) '' K
  let L₀ : Set Plane := rotEquiv (-μL) '' L
  have hK₀sym : IsOriginSymmetric K₀ := fun z => by
    simp only [K₀, mem_image]
    exact ⟨fun ⟨p, hp, hpe⟩ => ⟨-p, (hKsym p).mp hp, by rw [map_neg, hpe]⟩,
      fun ⟨p, hp, hpe⟩ => ⟨-p, (hKsym p).mp hp, by rw [map_neg, hpe, neg_neg]⟩⟩
  have hL₀sym : IsOriginSymmetric L₀ := fun z => by
    simp only [L₀, mem_image]
    exact ⟨fun ⟨p, hp, hpe⟩ => ⟨-p, (hLsym p).mp hp, by rw [map_neg, hpe]⟩,
      fun ⟨p, hp, hpe⟩ => ⟨-p, (hLsym p).mp hp, by rw [map_neg, hpe, neg_neg]⟩⟩
  have hK₀comp : IsCompact K₀ := hK.2.1.image (hrot_homeo (-μK)).continuous
  have hL₀comp : IsCompact L₀ := hL.2.1.image (hrot_homeo (-μL)).continuous
  have hL₀conv : Convex ℝ L₀ := hL.1.linear_image _
  have hK₀sub : K₀ ⊆ closedBall 0 1 := by
    rintro _ ⟨p, hp, rfl⟩; simpa [mem_closedBall, dist_zero_right, norm_rotEquiv] using hKsub hp
  have hL₀sub : closedBall 0 1 ⊆ L₀ := by rw [← rotEquiv_ball (-μL)]; exact image_mono hLsub
  have huK₀ : ∀ θ : ℝ, uvec θ ∈ K₀ ↔ uvec (μK + θ) ∈ K := fun θ => by
    simp only [K₀, mem_image]
    refine ⟨fun ⟨p, hp, hpe⟩ => ?_,
      fun h => ⟨uvec (μK + θ), h, by rw [rotEquiv_uvec]; congr 1; ring⟩⟩
    have := congrArg (rotEquiv μK) hpe
    rw [← rotEquiv_symm μK, LinearEquiv.apply_symm_apply, rotEquiv_uvec] at this; rwa [← this]
  have huL₀ : ∀ θ : ℝ, uvec θ ∈ interior L₀ ↔ uvec (μL + θ) ∈ interior L := fun θ => by
    rw [rotEquiv_image_interior (-μL) L]
    simp only [mem_image]
    refine ⟨fun ⟨p, hp, hpe⟩ => ?_,
      fun h => ⟨uvec (μL + θ), h, by rw [rotEquiv_uvec]; congr 1; ring⟩⟩
    have := congrArg (rotEquiv μL) hpe
    rw [← rotEquiv_symm μL, LinearEquiv.apply_symm_apply, rotEquiv_uvec] at this; rwa [← this]
  have hp_plus : uvec α ∈ K₀ := (huK₀ α).mpr hKright
  have hp_minus : uvec (-α) ∈ K₀ := (huK₀ (-α)).mpr (by simpa [sub_eq_add_neg] using hKleft)
  have hK₀_open : ∀ t ∈ Ioo (-α) α, uvec t ∉ K₀ := fun t ht hm => hKgap0 t ht ((huK₀ t).mp hm)
  have hK₀_open_pi : ∀ t ∈ Ioo (π - α) (π + α), uvec t ∉ K₀ := fun t ht hm => by
    have : uvec (t - π) ∈ K₀ := by
      have he : uvec t = -uvec (t - π) := by
        have := uvec_add_pi (t - π); convert this using 2; ring
      exact (hK₀sym _).mpr (he ▸ hm)
    exact hK₀_open (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩ this
  -- Four alternating angles in a half-turn: β < π + r - α < π - β < π + r + α < β + π
  let γ : ℝ := min α β
  have hγ0 : 0 < γ := lt_min hα0 hβ0
  let r : ℝ := -β + γ - α
  have ha1 : β < π + r - α := by
    dsimp [r, γ]
    have : 2 * β + 2 * α - min α β < π := by
      rcases le_total α β with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    linarith
  have ha2 : π + r - α < π - β := by dsimp [r]; linarith [min_le_left α β]
  have ha3 : π - β < π + r + α := by dsimp [r]; linarith
  have ha4 : π + r + α < β + π := by dsimp [r]; linarith [min_le_right α β]
  have hL1 : uvec β ∉ interior L₀ := fun h => hLright ((huL₀ β).mp h)
  have hL2 : uvec (π - β) ∉ interior L₀ := fun h => by
    have hni : uvec (-β) ∉ interior L₀ := fun hm => hLleft ((huL₀ (-β)).mp hm)
    apply hni
    have he : uvec (π - β) = -uvec (-β) := by
      have := uvec_add_pi (-β); convert this using 2; ring
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    exact mem_interior.mpr ⟨ball (uvec (-β)) ρ, fun q hq => by
      have : -q ∈ ball (uvec (π - β)) ρ := by
        rw [mem_ball, dist_eq_norm] at hq ⊢
        rw [he, show -q - -uvec (-β) = -(q - uvec (-β)) by abel, norm_neg]; exact hq
      simpa using (hL₀sym (-q)).mp (hb this), isOpen_ball, mem_ball_self hρ⟩
  have hψ₂_int : uvec (r + α) ∈ interior L₀ :=
    (huL₀ (r + α)).mpr (of_not_not (hLgap0 (r + α) ⟨by linarith, by linarith⟩))
  obtain ⟨ρL, hρL, hballL⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hψ₂_int)
  have hballL_neg : ball (-uvec (r + α)) ρL ⊆ L₀ := fun q hq => by
    have : -q ∈ ball (uvec (r + α)) ρL := by
      rw [mem_ball, dist_eq_norm] at hq ⊢
      rw [show -q - uvec (r + α) = -(q - -uvec (r + α)) by abel, norm_neg]; exact hq
    simpa using (hL₀sym (-q)).mp (hballL this)
  let η₁ : ℝ := min (min ((π + r - α - β) / 2) ((π - β - (π + r - α)) / 2))
    (min ((π + r + α - (π - β)) / 2) ((β + π - (π + r + α)) / 2))
  have hη₁ : 0 < η₁ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let η : ℝ := min (min η₁ (α / 2)) (min (ρL / 4) (π / 8))
  have hη0 : 0 < η := lt_min (lt_min hη₁ (half_pos hα0)) (lt_min (by positivity) (by positivity))
  have hη_le1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_α : η ≤ α / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_ρ : η ≤ ρL / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_pi : η ≤ π / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let sη : ℝ := sin (η / 2)
  have hsη : 0 < sη := sin_pos_of_pos_of_lt_pi (half_pos hη0) (by linarith)
  let δang : ℝ := min (η / 2) sη
  have hδang : 0 < δang := lt_min (half_pos hη0) hsη
  have hδang_η : δang ≤ η / 2 := min_le_left _ _
  have hδang_s : δang ≤ sη := min_le_right _ _
  have hcsq_strict : cos (α + δang / 2) ^ 2 < cos α ^ 2 := by
    have hlt : cos (α + δang / 2) < cos α := cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hα0)
      (by linarith only [hδang_η, hη_α, hα, pi_pos]) (by linarith only [hδang])
    have hnn : 0 ≤ cos (α + δang / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith only [hα0, hδang, pi_pos],
      show α + δang / 2 ≤ π / 2 by linarith only [hδang_η, hη_α, hα, pi_pos]⟩
    nlinarith only [hlt, hnn]
  have hτ_cont : ContinuousAt (fun t : ℝ => cos (α + t) ^ 2 - 2 * t) 0 := by fun_prop
  obtain ⟨τ₀, hτ₀, hτ₀_prop⟩ := Metric.eventually_nhds_iff.mp
    (hτ_cont.eventually (isOpen_Ioi.mem_nhds
      (show cos (α + δang / 2) ^ 2 < cos (α + 0) ^ 2 - 2 * 0 by simpa using hcsq_strict)))
  let τ : ℝ := min (min (τ₀ / 2) (δang / 4)) (min (1 / 8) (α / 4))
  have hτ0 : 0 < τ := lt_min (lt_min (half_pos hτ₀) (by positivity))
    (lt_min (by norm_num) (by positivity))
  have hτ_cos : cos (α + δang / 2) ^ 2 < cos (α + τ) ^ 2 - 2 * τ :=
    hτ₀_prop (y := τ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
      have hτ_le : τ ≤ τ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith)
  have hτ_δ : τ ≤ δang / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_α : τ ≤ α / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hcos_pos_p : 0 < cos (α + τ) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
  have hcos_lt : cos (α + τ) < cos (α - τ) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hcsq_lt : cos (α + τ) ^ 2 < cos (α - τ) ^ 2 := by nlinarith
  let b_hi : ℝ := (cos (α - τ) ^ 2 + cos (α + τ) ^ 2) / 2
  let b_lo : ℝ := cos (α + τ) ^ 2 - τ
  have hblo_pos : 0 < b_lo := by
    have : 0 ≤ cos (α + δang / 2) ^ 2 := sq_nonneg _
    dsimp [b_lo]; linarith
  have hbhi_lt1 : b_hi ≤ 1 := by
    have h1 : cos (α - τ) ^ 2 ≤ 1 := cos_sq_le_one _
    have h2 : cos (α + τ) ^ 2 ≤ 1 := cos_sq_le_one _
    dsimp [b_hi]; linarith
  have hblo_lt_bhi : b_lo < b_hi := by dsimp [b_lo, b_hi]; linarith
  -- Compactness 1: far from ±uvec α and ±uvec (-α)
  obtain ⟨σ₁, hσ₁, hfar1⟩ := symm_radial_slack hK₀comp hK₀sym hK₀sub hK₀_open hα0 hδang hτ0 hτ_δ
    (by linarith only [hδang_η, hη_α, hα, pi_pos]) hτ_cos
  -- Compactness 2 for b_hi
  let c_mid : ℝ := (b_hi + cos (α + τ) ^ 2) / 2
  have hcmid_gt : cos (α + τ) ^ 2 < c_mid := by dsimp [c_mid, b_hi]; linarith
  have hcomp2 : ∃ σ₂ : ℝ, 0 < σ₂ ∧ ∀ p ∈ K₀, c_mid ≤ ⟪uvec τ, p⟫ ^ 2 →
      2 * τ ≤ ‖p - uvec α‖ → 2 * τ ≤ ‖p + uvec α‖ → ‖p‖ ≤ 1 - σ₂ := by
    let F : Set Plane := {p ∈ K₀ | c_mid ≤ ⟪uvec τ, p⟫ ^ 2 ∧
      2 * τ ≤ ‖p - uvec α‖ ∧ 2 * τ ≤ ‖p + uvec α‖}
    have hFc : IsCompact F := hK₀comp.inter_right
      ((isClosed_inner_sq_ge c_mid (uvec τ)).inter
        ((isClosed_norm_sub_ge (2 * τ) (uvec α)).inter
          (isClosed_norm_add_ge (2 * τ) (uvec α))))
    by_cases hne : F.Nonempty
    · obtain ⟨pm, hpmF, hpm_max⟩ := hFc.exists_isMaxOn hne continuous_norm.continuousOn
      have hlt1 : ‖pm‖ < 1 := by
        refine lt_of_le_of_ne (by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpmF.1)
          (fun h1 => ?_)
        obtain ⟨θ₀, ⟨hlo, hhi⟩, hθ₀⟩ := exists_uvec_eq pm h1 (-α)
        let ψ : ℝ := if θ₀ < π - α then θ₀ else θ₀ - π
        have hψ_bd : -α ≤ ψ ∧ ψ < π - α := by dsimp [ψ]; split_ifs <;> constructor <;> linarith
        have huψ_mem : uvec ψ ∈ K₀ := by
          dsimp [ψ]; split_ifs
          · exact hθ₀ ▸ hpmF.1
          · have : uvec θ₀ = -uvec (θ₀ - π) := by
              have := uvec_add_pi (θ₀ - π); convert this using 2; ring
            exact (hK₀sym _).mpr (by rw [← this, hθ₀]; exact hpmF.1)
        have hpm_pm : pm = uvec ψ ∨ pm = -uvec ψ := by
          dsimp [ψ]; split_ifs
          · exact Or.inl hθ₀.symm
          · right; rw [← hθ₀]; have := uvec_add_pi (θ₀ - π); rw [← this]; congr 1; ring
        have hcsq_eq : ⟪uvec τ, pm⟫ ^ 2 = cos (ψ - τ) ^ 2 := by
          rcases hpm_pm with he | he
          · rw [he, inner_uvec, ← cos_neg, neg_sub]
          · rw [he, inner_neg_right, inner_uvec, ← cos_neg, neg_sub]; ring
        rcases eq_or_lt_of_le hψ_bd.1 with heq | hgt
        · rw [← heq, show -α - τ = -(α + τ) by ring, cos_neg] at hcsq_eq
          linarith [hpmF.2.1]
        · have hge_a : α ≤ ψ := by by_contra hl; exact hK₀_open ψ ⟨hgt, not_le.mp hl⟩ huψ_mem
          rcases lt_or_ge ψ (α + 2 * τ) with hl2 | hg2
          · have hd : ‖uvec ψ - uvec α‖ < 2 * τ :=
              (norm_uvec_sub_le ψ α).trans_lt (by rw [abs_of_nonneg (by linarith)]; linarith)
            rcases hpm_pm with he | he
            · rw [← he] at hd; linarith [hpmF.2.2.1]
            · have : ‖pm + uvec α‖ = ‖uvec ψ - uvec α‖ := by
                rw [he, show -uvec ψ + uvec α = -(uvec ψ - uvec α) by abel, norm_neg]
              linarith [hpmF.2.2.2]
          · have hle : cos (ψ - τ) ^ 2 ≤ cos (α + τ) ^ 2 := by
              rcases le_total (ψ - τ) (π / 2) with hp | hp
              · have hc : cos (ψ - τ) ≤ cos (α + τ) :=
                  cos_le_cos_of_nonneg_of_le_pi (by linarith only [hα0, hτ0])
                    (by linarith only [hp, pi_pos]) (by linarith)
                have hnn : 0 ≤ cos (ψ - τ) :=
                  cos_nonneg_of_mem_Icc ⟨by linarith, hp⟩
                nlinarith only [hc, hnn]
              · have hc : cos (π - (ψ - τ)) ≤ cos (α + τ) :=
                  cos_le_cos_of_nonneg_of_le_pi (by linarith only [hα0, hτ0])
                    (by linarith only [hp, pi_pos]) (by linarith only [hψ_bd.2, hτ0])
                have hnn : 0 ≤ cos (π - (ψ - τ)) := cos_nonneg_of_mem_Icc
                  ⟨by linarith only [hψ_bd.2, hτ0, hα0, pi_pos],
                   show π - (ψ - τ) ≤ π / 2 by linarith only [hp]⟩
                have hcs : cos (π - (ψ - τ)) ^ 2 = cos (ψ - τ) ^ 2 := by rw [cos_pi_sub]; ring
                nlinarith only [hc, hnn, hcs]
            linarith only [hle, hcsq_eq, hpmF.2.1, hcmid_gt]
      exact ⟨1 - ‖pm‖, by linarith only [hlt1], fun p hp h1 h2 h3 => by
        have hle : ‖p‖ ≤ ‖pm‖ := hpm_max ⟨hp, h1, h2, h3⟩; linarith only [hle]⟩
    · exact ⟨1 / 2, by norm_num, fun p hp h1 h2 h3 => False.elim (hne ⟨p, hp, h1, h2, h3⟩)⟩
  obtain ⟨σ₂, hσ₂, hfar2⟩ := hcomp2
  -- Choose ε > 0
  let ε : ℝ := min
    (min (1 / 20) (min (τ / 4) ((b_hi - c_mid) / 4)))
    (min (min (σ₁ / 4) (σ₂ / 4)) (min (sη / 8) (ρL / 8)))
  have hε0 : 0 < ε := by
    have : 0 < b_hi - c_mid := by dsimp [c_mid, b_hi]; linarith
    refine lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hε_10 : ε < 1 / 10 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hε_τ : 2 * ε < τ := by
    have h : ε ≤ τ / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h, hτ0]
  have hε_cmid : c_mid ≤ b_hi - 2 * ε := by
    have h : ε ≤ (b_hi - c_mid) / 4 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hlt : c_mid < b_hi := by dsimp [c_mid, b_hi]; linarith only [hcsq_lt]
    linarith only [h, hlt]
  have hε_σ₁ : 2 * ε < σ₁ := by
    have h : ε ≤ σ₁ / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [h, hσ₁]
  have hε_σ₂ : 2 * ε < σ₂ := by
    have h : ε ≤ σ₂ / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [h, hσ₂]
  have hε_sη : 4 * ε < sη := by
    have h : ε ≤ sη / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h, hsη]
  have hε_ρ : 2 * ε < ρL / 2 := by
    have h : ε ≤ ρL / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h, hρL]
  let G : ℝ → Plane → Plane := fun b p => rotEquiv r (linPert τ ε b p)
  have hG_hi : ∀ p ∈ K₀, G b_hi p ∈ L₀ := by
    intro p hpK
    have hp1 : ‖p‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpK
    have hbhi0 : 0 ≤ b_hi := le_of_lt (hblo_pos.trans hblo_lt_bhi)
    by_cases hin : ⟪uvec τ, p⟫ ^ 2 ≤ b_hi - 2 * ε
    · exact hL₀sub (by rw [mem_closedBall, dist_zero_right]; dsimp [G]; rw [norm_rotEquiv]
                       exact linPert_norm_le_one hbhi0 hbhi_lt1 hε0 hε_10 hp1 hin)
    · push Not at hin
      by_cases hn1 : ‖p - uvec α‖ < 2 * τ
      · refine hballL ?_
        rw [mem_ball, dist_eq_norm]; dsimp [G]
        rw [← rotEquiv_uvec r α, ← map_sub, norm_rotEquiv,
          show linPert τ ε b_hi p - uvec α = (linPert τ ε b_hi p - p) + (p - uvec α) by abel]
        have hn := norm_add_le (linPert τ ε b_hi p - p) (p - uvec α)
        have hlp := norm_linPert_sub (τ := τ) (ε := ε) hbhi0 hbhi_lt1 hε0 hp1
        have h2τ : 2 * τ < ρL / 2 := by linarith only [hτ_δ, hδang_η, hη_ρ, hρL]
        linarith only [hn, hlp, hn1, h2τ, hε_ρ]
      · by_cases hn2 : ‖p + uvec α‖ < 2 * τ
        · refine hballL_neg ?_
          rw [mem_ball, dist_eq_norm]; dsimp [G]
          rw [← rotEquiv_uvec r α, ← map_neg, ← map_sub, norm_rotEquiv,
            show linPert τ ε b_hi p - -uvec α = (linPert τ ε b_hi p - p) + (p + uvec α) by abel]
          have hn := norm_add_le (linPert τ ε b_hi p - p) (p + uvec α)
          have hlp := norm_linPert_sub (τ := τ) (ε := ε) hbhi0 hbhi_lt1 hε0 hp1
          have h2τ : 2 * τ < ρL / 2 := by linarith only [hτ_δ, hδang_η, hη_ρ, hρL]
          linarith only [hn, hlp, hn2, h2τ, hε_ρ]
        · push Not at hn1 hn2
          have hpn := hfar2 p hpK (by linarith only [hin, hε_cmid]) hn1 hn2
          refine hL₀sub (by
            rw [mem_closedBall, dist_zero_right]; dsimp [G]; rw [norm_rotEquiv]
            have : linPert τ ε b_hi p = p + (linPert τ ε b_hi p - p) := by abel
            rw [this]
            have hadd := norm_add_le p (linPert τ ε b_hi p - p)
            have hlp := norm_linPert_sub (τ := τ) (ε := ε) hbhi0 hbhi_lt1 hε0 hp1
            linarith only [hadd, hlp, hpn, hε_σ₂])
  obtain ⟨bstar, ⟨hblo_le, hbhi_ge⟩, hG_star, hsl⟩ :=
    slide_contact (P := fun b p => b - 2 * ε ≤ ⟪uvec τ, p⟫ ^ 2)
      hK₀comp hL₀comp.isClosed hL₀sub (continuous_linPert_G r τ ε)
      (isClosed_le (continuous_fst.sub continuous_const)
        ((continuous_const.inner continuous_snd).pow 2))
      (fun b hb p hpK hnot => by
        by_contra hlt; push Not at hlt
        have h0 : 0 ≤ b := le_of_lt (hblo_pos.trans_le hb.1)
        have h1 : b ≤ 1 := hb.2.trans hbhi_lt1
        have hp1 : ‖p‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK₀sub hpK
        exact hnot (hL₀sub (by
          rw [mem_closedBall, dist_zero_right]; dsimp [G]
          rw [norm_rotEquiv]; exact linPert_norm_le_one h0 h1 hε0 hε_10 hp1 (le_of_lt hlt))))
      (le_of_lt hblo_lt_bhi) hG_hi
  have hbs0 : 0 ≤ bstar := le_of_lt (hblo_pos.trans_le hblo_le)
  have hbs1 : bstar ≤ 1 := hbhi_ge.trans hbhi_lt1
  let g₀ : Plane ≃ₗ[ℝ] Plane := linPertEquiv r τ ε bstar hbs0 hbs1 hε0 hε_10
  have hg₀_eq : ∀ p : Plane, g₀ p = G bstar p := linPertEquiv_apply r τ ε bstar hbs0 hbs1 hε0 hε_10
  have hg₀_sub : g₀ '' K₀ ⊆ L₀ := by rintro _ ⟨p, hp, rfl⟩; rw [hg₀_eq]; exact hG_star p hp
  have hdir_near : ∀ (p : Plane) (θ₀ : ℝ), ‖p‖ ≤ 1 → 1 ≤ ‖g₀ p‖ → ‖p - uvec θ₀‖ < δang →
      ∃ ψ ∈ Ioo (θ₀ + r - η) (θ₀ + r + η), g₀ p = ‖g₀ p‖ • uvec ψ := by
    intro p θ₀ hp1 hq1 hpnear
    have hlp := norm_linPert_sub (τ := τ) (ε := ε) hbs0 hbs1 hε0 hp1
    have hqd : ‖g₀ p - uvec (r + θ₀)‖ < δang + 2 * ε := by
      rw [hg₀_eq p, ← rotEquiv_uvec r θ₀, ← map_sub, norm_rotEquiv,
        show linPert τ ε bstar p - uvec θ₀ = (linPert τ ε bstar p - p) + (p - uvec θ₀) by abel]
      have hn := norm_add_le (linPert τ ε bstar p - p) (p - uvec θ₀)
      linarith only [hn, hlp, hpnear]
    have hqs : ‖g₀ p‖ - 1 ≤ 2 * ε := by
      have heq : ‖g₀ p‖ = ‖p + (linPert τ ε bstar p - p)‖ := by
        rw [hg₀_eq p, norm_rotEquiv]; congr 1; abel
      rw [heq]
      have hn := norm_add_le p (linPert τ ε bstar p - p)
      linarith only [hn, hlp, hp1]
    exact dir_near_of_close hq1 hη0 (by linarith only [hη_pi, pi_pos]) hqd hqs
      (show δang + 2 * (2 * ε) ≤ 2 * sη by linarith only [hδang_s, hε_sη])
  -- Point 2 (strict): -g₀ (uvec α) = g₀ (-uvec α) with norm > 1 and angle near π + r + α
  have hq2_gt : 1 < ‖g₀ (uvec α)‖ := by
    rw [hg₀_eq, norm_rotEquiv]
    refine linPert_norm_gt_one hbs0 hbs1 hε0 hε_10 (norm_uvec α) ?_
    rw [inner_uvec, ← cos_neg, neg_sub]
    dsimp [b_hi] at hbhi_ge; linarith only [hbhi_ge, hcsq_lt]
  obtain ⟨ψ₂₀, ⟨hψ₂lo, hψ₂hi⟩, hq2_eq⟩ := hdir_near (uvec α) α (le_of_eq (norm_uvec α))
    (le_of_lt hq2_gt) (by simp [hδang])
  let ψ₂ : ℝ := ψ₂₀ + π
  have hq2_mem : ‖g₀ (uvec α)‖ • uvec ψ₂ ∈ g₀ '' K₀ := by
    rw [show uvec ψ₂ = -uvec ψ₂₀ from uvec_add_pi ψ₂₀, smul_neg, ← hq2_eq, ← map_neg]
    exact ⟨-uvec α, (hK₀sym _).mp hp_plus, rfl⟩
  -- Point 1: find p₁ ∈ K₀ with 1 ≤ ‖g₀ p₁‖ and ‖p₁ - uvec (-α)‖ < δang
  have hex_p1 : ∃ p₁ ∈ K₀, 1 ≤ ‖g₀ p₁‖ ∧ ‖p₁ - uvec (-α)‖ < δang := by
    rcases hsl with heq_lo | ⟨p₁, hp₁K, hq1_ni, hq1_ge1, hge⟩
    · refine ⟨uvec (-α), hp_minus, ?_, by simp [hδang]⟩
      rw [hg₀_eq, norm_rotEquiv]
      refine le_of_lt (linPert_norm_gt_one hbs0 hbs1 hε0 hε_10 (norm_uvec (-α)) ?_)
      rw [inner_uvec, show τ - -α = α + τ by ring, heq_lo]; dsimp [b_lo]; linarith only [hτ0]
    · have hp1_in : cos (α + τ) ^ 2 - 2 * τ ≤ ⟪uvec τ, p₁⟫ ^ 2 := by
        dsimp [b_lo] at hblo_le; linarith only [hge, hblo_le, hε_τ]
      have hp1_1 : ‖p₁‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hK₀sub hp₁K
      have hlp := norm_linPert_sub (τ := τ) (ε := ε) hbs0 hbs1 hε0 hp1_1
      have hd : δang < ρL / 2 := by linarith only [hδang_η, hη_ρ, hρL]
      have hnot_p : δang ≤ ‖p₁ - uvec α‖ := by
        by_contra hl; push Not at hl
        refine hq1_ni (mem_interior.mpr ⟨ball (uvec (r + α)) ρL, hballL, isOpen_ball, ?_⟩)
        rw [mem_ball, dist_eq_norm]; dsimp [G]
        rw [← rotEquiv_uvec r α, ← map_sub, norm_rotEquiv,
          show linPert τ ε bstar p₁ - uvec α = (linPert τ ε bstar p₁ - p₁) + (p₁ - uvec α) by abel]
        have hn := norm_add_le (linPert τ ε bstar p₁ - p₁) (p₁ - uvec α)
        linarith only [hn, hlp, hl, hd, hε_ρ]
      have hnot_np : δang ≤ ‖p₁ + uvec α‖ := by
        by_contra hl; push Not at hl
        refine hq1_ni (mem_interior.mpr ⟨ball (-uvec (r + α)) ρL, hballL_neg, isOpen_ball, ?_⟩)
        rw [mem_ball, dist_eq_norm]; dsimp [G]
        rw [← rotEquiv_uvec r α, ← map_neg, ← map_sub, norm_rotEquiv,
          show linPert τ ε bstar p₁ - -uvec α =
            (linPert τ ε bstar p₁ - p₁) + (p₁ + uvec α) by abel]
        have hn := norm_add_le (linPert τ ε bstar p₁ - p₁) (p₁ + uvec α)
        linarith only [hn, hlp, hl, hd, hε_ρ]
      by_cases hm1 : ‖p₁ - uvec (-α)‖ < δang
      · exact ⟨p₁, hp₁K, by rwa [hg₀_eq], hm1⟩
      · by_cases hm2 : ‖p₁ + uvec (-α)‖ < δang
        · refine ⟨-p₁, (hK₀sym _).mp hp₁K, by rw [map_neg, norm_neg, hg₀_eq]; exact hq1_ge1, ?_⟩
          rwa [show -p₁ - uvec (-α) = -(p₁ + uvec (-α)) by abel, norm_neg]
        · push Not at hm1 hm2
          have hpn := hfar1 p₁ hp₁K hp1_in hnot_p hnot_np hm1 hm2
          have hn := norm_add_le p₁ (linPert τ ε bstar p₁ - p₁)
          have hlt1 : ‖G bstar p₁‖ < 1 := by
            dsimp [G]; rw [norm_rotEquiv,
              show linPert τ ε bstar p₁ = p₁ + (linPert τ ε bstar p₁ - p₁) by abel]
            linarith only [hn, hlp, hpn, hε_σ₁]
          linarith only [hq1_ge1, hlt1]
  obtain ⟨p₁, hp₁K, hq1_ge1, hp1_minus⟩ := hex_p1
  obtain ⟨ψ₁₀, ⟨hψ₁lo, hψ₁hi⟩, hq1_eq⟩ := hdir_near p₁ (-α)
    (by simpa [mem_closedBall, dist_zero_right] using hK₀sub hp₁K) hq1_ge1 hp1_minus
  let ψ₁ : ℝ := ψ₁₀ + π
  have hq1_mem : ‖g₀ p₁‖ • uvec ψ₁ ∈ g₀ '' K₀ := by
    rw [show uvec ψ₁ = -uvec ψ₁₀ from uvec_add_pi ψ₁₀, smul_neg, ← hq1_eq, ← map_neg]
    exact ⟨-p₁, (hK₀sym _).mp hp₁K, rfl⟩
  have hMsym : IsOriginSymmetric (g₀ '' K₀) := fun z => by
    simp only [mem_image]
    exact ⟨fun ⟨p, hp, hpe⟩ => ⟨-p, (hK₀sym p).mp hp, by rw [map_neg, hpe]⟩,
      fun ⟨p, hp, hpe⟩ => ⟨-p, (hK₀sym p).mp hp, by rw [map_neg, hpe, neg_neg]⟩⟩
  have hη1a : η ≤ (π + r - α - β) / 2 :=
    hη_le1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη1b : η ≤ (π - β - (π + r - α)) / 2 :=
    hη_le1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη1c : η ≤ (π + r + α - (π - β)) / 2 :=
    hη_le1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1d : η ≤ (β + π - (π + r + α)) / 2 :=
    hη_le1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hno0 : HasNoEllipseBetween (g₀ '' K₀) L₀ :=
    hasNoEllipseBetween_of_four_symm hMsym hL₀sym hL₀conv
      (by dsimp [ψ₁]; linarith only [hψ₁lo, hη1a, hη0])
      (by dsimp [ψ₁]; linarith only [hψ₁hi, hη1b, hη0])
      (by dsimp [ψ₂]; linarith only [hψ₂lo, hη1c, hη0])
      (by dsimp [ψ₂]; linarith only [hψ₂hi, hη1d, hη0])
      hL1 hL2 hq1_ge1 hq2_gt hq1_mem hq2_mem
  let e : Plane ≃ₗ[ℝ] Plane := (rotEquiv (-μK)).trans (g₀.trans (rotEquiv μL))
  have he_img : e '' K = rotEquiv μL '' (g₀ '' K₀) := by
    dsimp only [e, K₀]; rw [image_image, image_image]; rfl
  refine ⟨e, ?_, ?_⟩
  · rw [he_img]; rintro _ ⟨q, hq, rfl⟩
    rcases hg₀_sub hq with ⟨w, hwL, hwq⟩
    rwa [show rotEquiv μL q = w by rw [← hwq, ← rotEquiv_symm μL, LinearEquiv.apply_symm_apply]]
  · rintro ⟨E, ⟨f, rfl⟩, hKE, hEL⟩
    refine hno0 ⟨rotEquiv (-μL) '' (f '' closedBall 0 1),
      ⟨f.trans (rotEquiv (-μL)).toAffineEquiv, by rw [image_image]; rfl⟩, ?_,
      image_mono hEL⟩
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨rotEquiv μL (g₀ q),
      hKE (by rw [he_img]; exact ⟨g₀ q, ⟨q, hq, rfl⟩, rfl⟩), ?_⟩
    rw [← rotEquiv_symm μL, LinearEquiv.symm_apply_apply]

/-! ### Section 8: Main theorem (affine and origin-symmetric linear parts) -/

private noncomputable def affine_homeo (f : Plane ≃ᵃ[ℝ] Plane) : Plane ≃ₜ Plane where
  toEquiv := f.toEquiv
  continuous_toFun := f.continuous_of_finiteDimensional
  continuous_invFun := f.symm.continuous_of_finiteDimensional

private lemma linearEquiv_det_ne_zero (e : Plane ≃ₗ[ℝ] Plane) : e.toLinearMap.det ≠ 0 := by
  have hmul : e.symm.toLinearMap.det * e.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    have : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext p; simp
    rw [this, LinearMap.det_id]
  exact right_ne_zero_of_mul_eq_one hmul

private lemma isConvexBody_affine_image {K : Set Plane} (hK : IsConvexBody K)
    (f : Plane ≃ᵃ[ℝ] Plane) : IsConvexBody (f '' K) :=
  ⟨hK.1.affine_image f.toAffineMap,
    hK.2.1.image f.continuous_of_finiteDimensional,
    by rw [show interior (f '' K) = f '' interior K from ((affine_homeo f).image_interior K).symm]
       exact hK.2.2.image _⟩

/-- MathOverflow 479376. Can one place an affine copy of K inside L with no
intermediate ellipse? The second part is the linear version for bodies
centrally symmetric about the origin. -/
theorem mathoverflow_479376 :
    (∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K → ¬ IsEllipse L →
      ∃ e : Plane ≃ᵃ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L) ∧
    (∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K → ¬ IsEllipse L →
      IsOriginSymmetric K → IsOriginSymmetric L →
      ∃ e : Plane ≃ₗ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L) := by
  refine ⟨?_, ?_⟩
  · intro K L hK hL hKne hLne
    obtain ⟨fK, hKfK, hfKmin⟩ := exists_min_circumscribed hK
    obtain ⟨fL, hfLL, hfLmax⟩ := exists_max_inscribed hL
    let K₁ : Set Plane := fK.symm '' K
    let L₁ : Set Plane := fL.symm '' L
    have hK₁sub : K₁ ⊆ closedBall 0 1 := by
      rintro _ ⟨p, hp, rfl⟩; rcases hKfK hp with ⟨w, hw, rfl⟩; simpa using hw
    have hL₁sub : closedBall 0 1 ⊆ L₁ := fun w hw =>
      ⟨fL w, hfLL ⟨w, hw, rfl⟩, fL.symm_apply_apply w⟩
    have hK₁ne : K₁ ≠ closedBall 0 1 := fun heq =>
      hKne ⟨fK, by
        rw [← heq]; dsimp only [K₁]; rw [← image_comp]
        ext z; simp⟩
    have hL₁ne : L₁ ≠ closedBall 0 1 := fun heq =>
      hLne ⟨fL, by
        rw [← heq]; dsimp only [L₁]; rw [← image_comp]
        ext z; simp⟩
    have hK₁min : ∀ g : Plane ≃ᵃ[ℝ] Plane, K₁ ⊆ g '' closedBall 0 1 →
        1 ≤ |g.linear.toLinearMap.det| := by
      intro g hg
      have hsub : K ⊆ (g.trans fK) '' closedBall 0 1 := fun p hp => by
        rcases hg ⟨p, hp, rfl⟩ with ⟨w, hw, hwg⟩
        exact ⟨w, hw, by simp [hwg]⟩
      have hle := hfKmin (g.trans fK) hsub
      have hdet : |(g.trans fK).linear.toLinearMap.det| =
          |fK.linear.toLinearMap.det| * |g.linear.toLinearMap.det| := by
        change |(fK.linear.toLinearMap.comp g.linear.toLinearMap).det| = _
        rw [LinearMap.det_comp, abs_mul]
      rw [hdet] at hle
      have hpos : 0 < |fK.linear.toLinearMap.det| :=
        abs_pos.mpr (linearEquiv_det_ne_zero fK.linear)
      exact (le_mul_iff_one_le_right hpos).mp hle
    have hL₁max : ∀ g : Plane ≃ᵃ[ℝ] Plane, g '' closedBall 0 1 ⊆ L₁ →
        |g.linear.toLinearMap.det| ≤ 1 := by
      intro g hg
      have hsub : (g.trans fL) '' closedBall 0 1 ⊆ L := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hg ⟨w, hw, rfl⟩ with ⟨q, hqL, hqg⟩
        have : fL (g w) = q := by rw [← hqg, fL.apply_symm_apply]
        simpa [this] using hqL
      have hle := hfLmax (g.trans fL) hsub
      have hdet : |(g.trans fL).linear.toLinearMap.det| =
          |fL.linear.toLinearMap.det| * |g.linear.toLinearMap.det| := by
        change |(fL.linear.toLinearMap.comp g.linear.toLinearMap).det| = _
        rw [LinearMap.det_comp, abs_mul]
      rw [hdet] at hle
      have hpos : 0 < |fL.linear.toLinearMap.det| :=
        abs_pos.mpr (linearEquiv_det_ne_zero fL.linear)
      exact (mul_le_iff_le_one_right hpos).mp hle
    obtain ⟨g, hgsub, hgno⟩ := general_unit_case
      (isConvexBody_affine_image hK fK.symm) (isConvexBody_affine_image hL fL.symm)
      hK₁sub hL₁sub hK₁ne hL₁ne hK₁min hL₁max
    let e : Plane ≃ᵃ[ℝ] Plane := fK.symm.trans (g.trans fL)
    have he_img : e '' K = fL '' (g '' K₁) := by
      dsimp only [e, K₁]; rw [image_image, image_image]; rfl
    refine ⟨e, ?_, ?_⟩
    · rw [he_img]; rintro _ ⟨q, hq, rfl⟩
      rcases hgsub hq with ⟨w, hwL, hwq⟩
      rwa [show fL q = w by rw [← hwq, fL.apply_symm_apply]]
    · rintro ⟨E, ⟨f, rfl⟩, hKE, hEL⟩
      refine hgno ⟨fL.symm '' (f '' closedBall 0 1),
        ⟨f.trans fL.symm, by rw [image_image]; rfl⟩, ?_, image_mono hEL⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨fL (g q), hKE (by rw [he_img]; exact ⟨g q, ⟨q, hq, rfl⟩, rfl⟩),
        fL.symm_apply_apply _⟩
  · intro K L hK hL hKne hLne hKsym hLsym
    obtain ⟨fK, hKfK, hfKmin⟩ := exists_min_circumscribed_symm hK hKsym
    obtain ⟨fL, hfLL, hfLmax⟩ := exists_max_inscribed_symm hL hLsym
    let K₁ : Set Plane := fK.symm '' K
    let L₁ : Set Plane := fL.symm '' L
    have hK₁sub : K₁ ⊆ closedBall 0 1 := by
      rintro _ ⟨p, hp, rfl⟩; rcases hKfK hp with ⟨w, hw, rfl⟩; simpa using hw
    have hL₁sub : closedBall 0 1 ⊆ L₁ := fun w hw =>
      ⟨fL w, hfLL ⟨w, hw, rfl⟩, fL.symm_apply_apply w⟩
    have hK₁ne : K₁ ≠ closedBall 0 1 := fun heq =>
      hKne ⟨fK.toAffineEquiv, by rw [← heq]; ext z; simp [K₁, mem_image]⟩
    have hL₁ne : L₁ ≠ closedBall 0 1 := fun heq =>
      hLne ⟨fL.toAffineEquiv, by rw [← heq]; ext z; simp [L₁, mem_image]⟩
    have hK₁sym : IsOriginSymmetric K₁ := fun z => by
      simp only [K₁, mem_image]
      exact ⟨fun ⟨p, hp, hpe⟩ => ⟨-p, (hKsym p).mp hp, by rw [map_neg, hpe]⟩,
        fun ⟨p, hp, hpe⟩ => ⟨-p, (hKsym p).mp hp, by rw [map_neg, hpe, neg_neg]⟩⟩
    have hL₁sym : IsOriginSymmetric L₁ := fun z => by
      simp only [L₁, mem_image]
      exact ⟨fun ⟨p, hp, hpe⟩ => ⟨-p, (hLsym p).mp hp, by rw [map_neg, hpe]⟩,
        fun ⟨p, hp, hpe⟩ => ⟨-p, (hLsym p).mp hp, by rw [map_neg, hpe, neg_neg]⟩⟩
    have hK₁min : ∀ g : Plane ≃ₗ[ℝ] Plane, K₁ ⊆ g '' closedBall 0 1 →
        1 ≤ |g.toLinearMap.det| := by
      intro g hg
      have hsub : K ⊆ (g.trans fK) '' closedBall 0 1 := fun p hp => by
        rcases hg ⟨p, hp, rfl⟩ with ⟨w, hw, hwg⟩
        exact ⟨w, hw, by simp [hwg]⟩
      have hle := hfKmin (g.trans fK) hsub
      rw [toLinearMap_trans, LinearMap.det_comp, abs_mul] at hle
      exact (le_mul_iff_one_le_right (abs_pos.mpr (linearEquiv_det_ne_zero fK))).mp hle
    have hL₁max : ∀ g : Plane ≃ₗ[ℝ] Plane, g '' closedBall 0 1 ⊆ L₁ →
        |g.toLinearMap.det| ≤ 1 := by
      intro g hg
      have hsub : (g.trans fL) '' closedBall 0 1 ⊆ L := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hg ⟨w, hw, rfl⟩ with ⟨q, hqL, hqg⟩
        simpa [show fL (g w) = q by rw [← hqg, fL.apply_symm_apply]] using hqL
      have hle := hfLmax (g.trans fL) hsub
      rw [toLinearMap_trans, LinearMap.det_comp, abs_mul] at hle
      exact (mul_le_iff_le_one_right (abs_pos.mpr (linearEquiv_det_ne_zero fL))).mp hle
    obtain ⟨g, hgsub, hgno⟩ := symm_unit_case
      (isConvexBody_affine_image hK fK.symm.toAffineEquiv)
      (isConvexBody_affine_image hL fL.symm.toAffineEquiv)
      hK₁sym hL₁sym hK₁sub hL₁sub hK₁ne hL₁ne hK₁min hL₁max
    let e : Plane ≃ₗ[ℝ] Plane := fK.symm.trans (g.trans fL)
    have he_img : e '' K = fL '' (g '' K₁) := by
      dsimp only [e, K₁]; rw [image_image, image_image]; rfl
    refine ⟨e, ?_, ?_⟩
    · rw [he_img]; rintro _ ⟨q, hq, rfl⟩
      rcases hgsub hq with ⟨w, hwL, hwq⟩
      have hfq : fL q = w := by rw [← hwq]; exact fL.apply_symm_apply w
      rwa [hfq]
    · rintro ⟨E, ⟨f, rfl⟩, hKE, hEL⟩
      refine hgno ⟨fL.symm '' (f '' closedBall 0 1),
        ⟨f.trans fL.symm.toAffineEquiv, by rw [image_image]; rfl⟩, ?_, image_mono hEL⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨fL (g q), hKE (by rw [he_img]; exact ⟨g q, ⟨q, hq, rfl⟩, rfl⟩),
        fL.symm_apply_apply _⟩

/-- General affine case of MathOverflow 479376: for any two non-elliptical planar convex bodies
`K, L`, some invertible affine image `e '' K ⊆ L` admits no sandwiched ellipse. -/
theorem mathoverflow_479376_affine (K L : Set Plane)
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hKe : ¬ IsEllipse K) (hLe : ¬ IsEllipse L) :
    ∃ e : Plane ≃ᵃ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L :=
  mathoverflow_479376.1 K L hK hL hKe hLe

/-- Origin-symmetric linear case of MathOverflow 479376 (and Conjecture 5.5 of Aubrun and
Müller-Hermes, *J. Funct. Anal.* 289, 2025): for any two non-elliptical origin-symmetric planar
convex bodies `K, L`, some invertible linear image `e '' K ⊆ L` admits no sandwiched ellipse. -/
theorem mathoverflow_479376_symmetric (K L : Set Plane)
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hKe : ¬ IsEllipse K) (hLe : ¬ IsEllipse L)
    (hKs : IsOriginSymmetric K) (hLs : IsOriginSymmetric L) :
    ∃ e : Plane ≃ₗ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L :=
  mathoverflow_479376.2 K L hK hL hKe hLe hKs hLs

end Mathoverflow479376

/-- Affirmative resolution of both parts of MathOverflow 479376 (Guillaume Aubrun, 2024; and
Conjecture 5.5 of Aubrun and Müller-Hermes, *J. Funct. Anal.* 289, 2025). -/
theorem OMA.solution : type_of% @OMA.S_mo_479376.main :=
  Mathoverflow479376.mathoverflow_479376
