import OMAStatements.S_mo_207825
import Mathlib

-- Problem: mo-207825
-- Upstream: https://mathoverflow.net/questions/207825
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207825

open OMA.S_mo_207825

theorem left_id {F : Type} [Field F] (A : Mat2 F) :
    matMul matId A = A := by
  funext i j
  fin_cases i <;> simp [matMul, matId]

theorem lower_det {F : Type} [Field F] (x : F) :
    matDet (slLower x) = 1 := by
  simp [matDet, slLower]

theorem shell_formula {F : Type} [Field F] (r z : F) (m : Nat) :
    1 + (∑ k ∈ Finset.range m, (1 - r) * z ^ (k + 1)) - r * z ^ (m + 1) =
      (1 - r * z) * (∑ k ∈ Finset.range (m + 1), z ^ k) := by
  have h₁ : (∑ k ∈ Finset.range (m + 1), z ^ k) =
      (∑ k ∈ Finset.range m, z ^ (k + 1)) + 1 := by
    rw [Finset.sum_range_succ']
    simp
  have h₂ : z * (∑ k ∈ Finset.range (m + 1), z ^ k) =
      (∑ k ∈ Finset.range m, z ^ (k + 1)) + z ^ (m + 1) := by
    rw [Finset.mul_sum]
    simp only [← pow_succ']
    rw [Finset.sum_range_succ]
  rw [← Finset.mul_sum, sub_mul, one_mul, sub_mul, one_mul, mul_assoc, h₂, h₁]
  ring

end OMA.Aux_mo_207825

theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  open OMA.S_mo_207825 OMA.Aux_mo_207825 in
  intro F _
  constructor
  · intro a u ha
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, slW0]
    · simp [matDet, slUpper]
    · simp [matDet, slLower]
    · simp [matDet, slDiag, ha]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matId, slW0, slW0Inv]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matId, slW0, slW0Inv]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slUpper, slLower, slDiag]
      all_goals field_simp [ha]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slLower, slDiag]
      all_goals field_simp [ha]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slW0Inv, slUpper, slLower]
    · field_simp [ha]
  · constructor
    · intro x hx
      have hB : matDet (slBorel x⁻¹ x) = 1 := by
        simp [slBorel, matDet, matMul, slDiag, slUpper, hx]
      have hK : matDet (iwasawaK x) = 1 := by
        simp [matDet, iwasawaK]
      have hfac : slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [slLower, matMul, slBorel, slDiag, slUpper, iwasawaK, hx]
      refine ⟨hB, hK, hfac, ?_⟩
      intro inO χ f0 h0 h1 hn1 hleft hright
      constructor
      · intro hxO
        rw [← left_id (slLower x)]
        apply hright _ _ (lower_det x)
        intro i j
        fin_cases i <;> fin_cases j <;> simp [slLower, h0, h1, hxO]
      · intro hixO
        rw [hfac, hleft _ _ _ (inv_ne_zero hx)]
        congr 1
        rw [← left_id (iwasawaK x)]
        apply hright _ _ hK
        intro i j
        fin_cases i <;> fin_cases j <;> simp [iwasawaK, h0, h1, hn1, hixO]
    · intro q z n
      have hs : shellWhittaker q z n =
          (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) :=
        shell_formula q⁻¹ z (2 * n)
      refine ⟨hs, ?_, ?_⟩
      · rw [hs]
        calc
          _ = (1 - q⁻¹ * z) * ((∑ k ∈ Finset.range (2 * n + 1), z ^ k) * (1 - z)) := by ring
          _ = _ := by rw [geom_sum_mul_neg]
      · intro α hα
        rw [shellWhittaker, shell_formula]
        rw [← mul_assoc, mul_comm (α ^ (2 * n)), mul_assoc]
        congr 1
        rw [Finset.mul_sum, sl2CrystalSum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k ≤ 2 * n := by
          have := Finset.mem_range.mp hk
          omega
        rw [pow_sub₀ α hα hkm, ← inv_pow, pow_right_comm (α⁻¹) 2 k, pow_two]
        ring
