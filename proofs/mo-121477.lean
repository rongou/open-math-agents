import OMAStatements.S_mo_121477
import Mathlib

open Matrix MeasureTheory
open scoped Matrix MatrixOrder
open OMA.S_mo_121477

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  have hHsym : Hᵀ = H := by
    have h1 := hH.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hq : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
    intro A x
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine ⟨fun A => ⟨fun hsub => ?_, fun hpsd => ?_⟩, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_sub, Matrix.transpose_mul, hHsym, Matrix.mul_assoc]
    · rw [star_trivial, hq]
      have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      by_cases hx : x ⬝ᵥ x = 0
      · have hx0 : x = 0 := dotProduct_self_eq_zero.mp hx
        subst hx0
        simp
      · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hnn (Ne.symm hx)
        obtain ⟨r, hr, hrr⟩ : ∃ r : ℝ, 0 < r ∧ r * r = x ⬝ᵥ x :=
          ⟨Real.sqrt (x ⬝ᵥ x), Real.sqrt_pos.mpr hpos, Real.mul_self_sqrt hnn⟩
        have hmem : (r⁻¹ • x) ∈ ellipse 1 := by
          simp only [ellipse, Set.mem_ofPred_eq, Matrix.one_mulVec, smul_dotProduct,
            dotProduct_smul, smul_eq_mul]
          rw [← hrr]
          field_simp
          exact le_rfl
        have h2 : A *ᵥ (r⁻¹ • x) ∈ ellipse H := hsub ⟨_, hmem, rfl⟩
        simp only [ellipse, Set.mem_ofPred_eq, Matrix.mulVec_smul, smul_dotProduct,
          dotProduct_smul, smul_eq_mul] at h2
        rw [← mul_assoc, ← mul_inv, hrr, inv_mul_le_iff₀ hpos] at h2
        linarith
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hpsd.dotProduct_mulVec_nonneg x
    rw [star_trivial, hq] at h1
    simp only [ellipse, Set.mem_ofPred_eq, Matrix.one_mulVec] at hx ⊢
    linarith
  · obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) ℝ, H = Bᵀ * B := by
      refine ⟨CFC.sqrt H, ?_⟩
      have h1 : (CFC.sqrt H).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).1
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, h1.eq,
        CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef)]
    have hdet : H.det = B.det * B.det := by rw [hB, Matrix.det_mul, Matrix.det_transpose]
    have hBdet : B.det ≠ 0 := by
      intro h0
      have h3 := hH.det_pos
      rw [hdet, h0] at h3
      simp at h3
    have hset : ellipse H = (Matrix.toLin' B) ⁻¹' (ellipse 1) := by
      ext x
      simp only [ellipse, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply,
        Matrix.one_mulVec]
      rw [hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have := isAddHaarMeasure_volume_pi (Fin 2)
    rw [hset, Measure.addHaar_preimage_linearMap volume
      (by rwa [LinearMap.det_toLin'] : LinearMap.det (Matrix.toLin' B) ≠ 0), LinearMap.det_toLin',
      hdet, Real.sqrt_mul_self_eq_abs, abs_inv]
