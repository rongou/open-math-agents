import OMAStatements.S_mo_362948
import Mathlib

open scoped Matrix

namespace OMA.S_mo_362948

def D : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, 1, 1, -1, -1, -1]

lemma DD : D * D = 1 := by
  unfold D
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i; fin_cases i <;> simp

def Dg : GL6 := ⟨D, D, DD, DD⟩

lemma qD (v : Fin 6 → ℝ) : q (D *ᵥ v) = - q v := by
  unfold q D
  simp [Matrix.mulVec_diagonal]
  ring

end OMA.S_mo_362948

open OMA.S_mo_362948

open scoped Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362948.main) := by
  intro h
  have hm : Matrix.ProjGenLinGroup.mk Dg ∈
      Matrix.ProjGenLinGroup.mk '' preserves := by
    refine ⟨Dg, ?_, rfl⟩
    intro v
    show q (D *ᵥ v) = 0 ↔ _
    rw [qD]
    simp
  rw [h] at hm
  obtain ⟨B, hB, hBe⟩ := hm
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hBe
  have hv := congrArg (fun M : GL (Fin 6) ℝ => M.val) hu
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar] at hv
  set v : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1] with hvdef
  have h1 := hB (((u : ℝ)) • v)
  have h2 : B.val *ᵥ ((u : ℝ) • v) = D *ᵥ v := by
    have := congrArg (fun M => M *ᵥ v) hv
    change _ = (Dg).val *ᵥ v
    rw [← this, ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
  rw [h2, qD] at h1
  have : q ((u : ℝ) • v) = (u : ℝ)^2 := by
    simp [q, hvdef]; ring
  rw [this] at h1
  have h3 : q v = 1 := by simp [q, hvdef]
  rw [h3] at h1
  nlinarith [sq_nonneg (u : ℝ)]

