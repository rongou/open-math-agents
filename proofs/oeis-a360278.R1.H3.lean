import OMAReductions.R_oeis_a360278_R1
import Mathlib

open OMA.S_oeis_a360278

namespace OMA.P_a360278H3

theorem root_exists (A : ℤ) : ∃ α : ℂ, α ^ 2 = (A : ℂ) * α - 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-(A : ℂ)) 1)
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨s, hs⟩
  exact ⟨x, by linear_combination hx⟩

theorem v_eq (A : ℤ) (α : ℂ) (hα : α ^ 2 = (A : ℂ) * α - 1) (m : ℕ) :
    ((vM A m : ℤ) : ℂ) = α ^ m + ((A : ℂ) - α) ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp only [vM]; push_cast; ring
    | 1, _ => simp only [vM]; ring
    | k + 2, ih =>
      rw [show vM A (k + 2) = A * vM A (k + 1) - vM A k from rfl]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hβ : ((A : ℂ) - α) ^ 2 = (A : ℂ) * ((A : ℂ) - α) - 1 := by linear_combination hα
      linear_combination (-(α ^ k)) * hα + (-(((A : ℂ) - α) ^ k)) * hβ

theorem u_key (A : ℤ) (α : ℂ) (hα : α ^ 2 = (A : ℂ) * α - 1) (m : ℕ) :
    α * ((uM A (m + 1) : ℤ) : ℂ) - ((uM A m : ℤ) : ℂ) = α ^ (m + 1) := by
  induction m with
  | zero => simp [uM]
  | succ k ih =>
    rw [show uM A (k + 1 + 1) = A * uM A (k + 1) - uM A k from rfl]
    push_cast
    linear_combination (-((uM A (k + 1) : ℤ) : ℂ)) * hα + α * ih

theorem geom (A : ℤ) (α : ℂ) (hα : α ^ 2 = (A : ℂ) * α - 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), α ^ (2 * j) = α ^ n * ((uM A (n + 1) : ℤ) : ℂ) := by
  induction n with
  | zero => simp [uM]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have := u_key A α hα (k + 1)
    linear_combination (-(α ^ k)) * this

theorem geom' (A : ℤ) (α : ℂ) (hα : α ^ 2 = (A : ℂ) * α - 1) (n : ℕ) :
    1 + ∑ j : Fin n, α ^ ((j : ℕ) + 1) * α ^ ((j : ℕ) + 1) = α ^ n * ((uM A (n + 1) : ℤ) : ℂ) := by
  rw [← geom A α hα n, Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun j => α ^ (j + 1) * α ^ (j + 1)) n, add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro j _; ring

open Matrix in
theorem main_eq (A : ℤ) (n : ℕ) :
    ((D (vM A) n : ℤ) : ℂ) = (((uM A (n + 1)) ^ 2 - (n : ℤ) ^ 2 : ℤ) : ℂ) := by
  obtain ⟨α, hα⟩ := root_exists A
  set β : ℂ := (A : ℂ) - α with hβdef
  have hβ : β ^ 2 = (A : ℂ) * β - 1 := by rw [hβdef]; linear_combination hα
  have hαβ : α * β = 1 := by rw [hβdef]; linear_combination -hα
  have hv : ∀ m, ((vM A m : ℤ) : ℂ) = α ^ m + β ^ m := fun m => by
    rw [hβdef]; exact v_eq A α hα m
  clear_value β
  let U : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun j i => (![α, β] i) ^ ((j : ℕ) + 1)
  have hM : (Int.castRingHom ℂ).mapMatrix
      (Matrix.of fun (j k : Fin n) =>
        vM A (((j : ℕ) + 1) + ((k : ℕ) + 1)) + if j = k then 1 else 0)
      = 1 + U * Uᵀ := by
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, U,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [eq_intCast, Int.cast_add, hv]
    split_ifs <;> push_cast <;> ring
  have hD : ((D (vM A) n : ℤ) : ℂ) = (1 + Uᵀ * U).det := by
    have h0 : ((D (vM A) n : ℤ) : ℂ) = (Int.castRingHom ℂ) (D (vM A) n) := rfl
    rw [h0, D, RingHom.map_det, hM, Matrix.det_one_add_mul_comm]
  have hn : ∑ j : Fin n, α ^ ((j : ℕ) + 1) * β ^ ((j : ℕ) + 1) = (n : ℂ) := by
    simp [← mul_pow, hαβ]
  have hn' : ∑ j : Fin n, β ^ ((j : ℕ) + 1) * α ^ ((j : ℕ) + 1) = (n : ℂ) := by
    simp [← mul_pow, mul_comm β α, hαβ]
  rw [hD, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, U,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false, zero_add]
  rw [geom' A α hα n, geom' A β hβ n, hn, hn']
  push_cast
  have : α ^ n * β ^ n = 1 := by rw [← mul_pow, hαβ, one_pow]
  linear_combination ((uM A (n + 1) : ℤ) : ℂ) ^ 2 * this

end OMA.P_a360278H3

theorem OMA.solution : OMA.R_oeis_a360278_R1.H3 := by
  intro A n _
  exact Int.cast_injective (OMA.P_a360278H3.main_eq A n)
