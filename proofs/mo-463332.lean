import OMAStatements.S_mo_463332
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_463332

theorem kost_comm_rep {k : Type} [CommRing k] (u : k) (g : Matrix (Fin 2) (Fin 2) k)
    (h : g * kostant u = kostant u * g) : g = centMat u (g 0 0) (g 1 0) := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h00 := congrFun (congrFun h 0) 0
  simp [kostant, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centMat]
  · rw [h00, mul_comm]
  · exact h10

theorem centMat_comm {k : Type} [CommRing k] (u a b : k) :
    centMat u a b * kostant u = kostant u * centMat u a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centMat, kostant, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem centMat_mul {k : Type} [CommRing k] (u a b c d : k) :
    centMat u a b * centMat u c d = centMat u (a * c + b * d * u) (b * c + a * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [centMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_463332.main := by
  intro k _ u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h
      exact ⟨_, _, kost_comm_rep u g h⟩
    · rintro ⟨a, b, rfl⟩
      exact centMat_comm u a b
  · intro g₁ g₂ h₁ h₂
    rw [kost_comm_rep u g₁ h₁, kost_comm_rep u g₂ h₂, centMat_mul, centMat_mul]
    congr 1 <;> ring
  · intro a b
    simp [centMat, Matrix.det_fin_two]
    ring
  · intro v hu hv
    intro S φ
    obtain ⟨w, hw⟩ : ∃ w : k, 2 * v * w = 1 := by
      obtain ⟨w, hw⟩ := hv.exists_right_inv
      exact ⟨w, hw⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have hb : g₁ 1 0 = g₂ 1 0 := by
        have : 2 * v * (g₁ 1 0 - g₂ 1 0) = 0 := by linear_combination e1 - e2
        have := congrArg (fun z => w * z) this
        simp only [mul_zero] at this
        linear_combination this - (g₁ 1 0 - g₂ 1 0) * hw
      have ha : g₁ 0 0 = g₂ 0 0 := by
        rw [hb] at e1
        exact add_right_cancel e1
      apply Subtype.ext
      simp only
      rw [kost_comm_rep u g₁ h₁, kost_comm_rep u g₂ h₂, ha, hb]
    · rintro ⟨x, y⟩
      refine ⟨⟨centMat u ((x + y) * v * w) ((x - y) * w), centMat_comm _ _ _⟩, ?_⟩
      simp only [φ, centMat, Prod.mk.injEq]
      simp
      constructor
      · linear_combination x * hw
      · linear_combination y * hw
    · rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
      simp only [φ]
      rw [kost_comm_rep u g₁ h₁, kost_comm_rep u g₂ h₂, centMat_mul]
      simp [centMat, hu]
      constructor <;> ring
    · rintro ⟨g, h⟩
      simp only [φ]
      rw [kost_comm_rep u g h]
      simp only [centMat, Matrix.det_fin_two_of, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [← IsUnit.mul_iff]
      have : g 0 0 * g 0 0 - g 1 0 * u * g 1 0 =
          (g 0 0 + g 1 0 * v) * (g 0 0 - g 1 0 * v) := by rw [hu]; ring
      rw [this]
