import OMAStatements.S_mo_98860
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.x196w1_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u w : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

theorem OMA.x196w1_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (d : Fin n → ℝ) : 0 ≤ d ⬝ᵥ (A *ᵥ d) ∧ (d ⬝ᵥ (A *ᵥ d) = 0 → d = 0) := by
  constructor
  · have := hA.posSemidef.dotProduct_mulVec_nonneg d
    simpa using this
  · intro h
    by_contra hd
    have := hA.dotProduct_mulVec_pos hd
    simp only [star_trivial] at this
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  intro n A b hA hb c xStar
  have hAi : A⁻¹.PosDef := hA.inv
  have hU : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set y := A⁻¹ *ᵥ b with hy
  have hAy : A *ᵥ y = b := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv A hU, one_mulVec]
  have hc : 0 < c := by
    have := hAi.dotProduct_mulVec_pos hb
    simpa using this
  have hcne : c ≠ 0 := ne_of_gt hc
  have hyb : y ⬝ᵥ b = c := dotProduct_comm _ _
  have hbx : b ⬝ᵥ xStar = 1 := by
    show b ⬝ᵥ (c⁻¹ • y) = 1
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hcne
  have hAx : A *ᵥ xStar = c⁻¹ • b := by
    show A *ᵥ (c⁻¹ • y) = c⁻¹ • b
    rw [mulVec_smul, hAy]
  have hval : xStar ⬝ᵥ (A *ᵥ xStar) = c⁻¹ := by
    rw [hAx]
    show (c⁻¹ • y) ⬝ᵥ (c⁻¹ • b) = c⁻¹
    rw [smul_dotProduct, dotProduct_smul, hyb, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : ∀ x : Fin n → ℝ, b ⬝ᵥ x = 1 →
      x ⬝ᵥ (A *ᵥ x) = xStar ⬝ᵥ (A *ᵥ xStar) + (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) := by
    intro x hx
    have h1 : (x - xStar) ⬝ᵥ (A *ᵥ xStar) = 0 := by
      rw [hAx, dotProduct_smul, sub_dotProduct, dotProduct_comm x b, dotProduct_comm xStar b,
        hx, hbx]
      simp
    have h2 : xStar ⬝ᵥ (A *ᵥ (x - xStar)) = 0 := by
      rw [OMA.x196w1_symm hA.isHermitian]; exact h1
    have e : x = xStar + (x - xStar) := by abel
    conv_lhs => rw [e]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2]
    ring
  refine ⟨hc, hbx, hval, fun x hx => ?_⟩
  have hk := key x hx
  obtain ⟨hnn, hz⟩ := OMA.x196w1_quad hA (x - xStar)
  refine ⟨by linarith, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have : (x - xStar) ⬝ᵥ (A *ᵥ (x - xStar)) = 0 := by linarith
  exact sub_eq_zero.mp (hz this)
