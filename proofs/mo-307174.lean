import OMAStatements.S_mo_307174
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307174.main) := by
  rintro ⟨n, Q, hsym, hadd, hsmul, heig, hspan⟩
  let u : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let uinv : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let E02 : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => if i = 0 ∧ j = 2 then 1 else 0
  let E12 : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => if i = 1 ∧ j = 2 then 1 else 0
  have hu_det : u.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [u]
  have hu_upper : ∀ i j : Fin 3, j < i → u i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [u]
  have hu_mul1 : u * uinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [u, uinv]
  have hu_mul2 : uinv * u = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [u, uinv]
  have hE02 : ∀ i j : Fin 3, j ≤ i → E02 i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [E02]
  have hE12 : ∀ i j : Fin 3, j ≤ i → E12 i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [E12]
  have hconj02 : uinv * E02 * u = E02 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [u, uinv, E02]
  have hconj12 : uinv * E12 * u = E12 + (-1 : ℂ) • E02 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [u, uinv, E12, E02]
  have hQ0 : ∀ k : Fin n, Q k E02 E02 = 0 := by
    intro k
    obtain ⟨lam, hlam⟩ := heig k u uinv hu_det hu_upper hu_mul1 hu_mul2
    have h1 := hlam E02 E02 hE02 hE02
    rw [hconj02] at h1
    have h2 := hlam E12 E02 hE12 hE02
    rw [hconj12, hconj02, hadd, hsmul] at h2
    by_cases hlam1 : lam = 1
    · rw [hlam1] at h2
      simpa using h2
    · have h3 : (lam - 1) * Q k E02 E02 = 0 := by
        calc
          (lam - 1) * Q k E02 E02 = lam * Q k E02 E02 - Q k E02 E02 := by ring
          _ = Q k E02 E02 - Q k E02 E02 := by rw [← h1]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hlam1)
  let R : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ → ℂ :=
    fun X Y => X 0 2 * Y 0 2
  have hR_sym : ∀ X Y, R X Y = R Y X := fun X Y => mul_comm _ _
  have hR_add : ∀ X₁ X₂ Y, R (X₁ + X₂) Y = R X₁ Y + R X₂ Y := by
    intro X₁ X₂ Y
    simp [R, add_mul]
  have hR_smul : ∀ (c : ℂ) X Y, R (c • X) Y = c * R X Y := by
    intro c X Y
    simp [R, mul_assoc]
  obtain ⟨c, hc⟩ := hspan R hR_sym hR_add hR_smul
  have heval := hc E02 E02 hE02 hE02
  simp [R, E02, hQ0] at heval
