import OMAStatements.S_mo_246932
open Matrix

open OMA.S_mo_246932

theorem OMA.solution : type_of% @OMA.S_mo_246932.main := by
  intro n d L e _ _ _
  let A : Matrix (Coordinates d) (Fin n) ℝ :=
    of fun u j => if u.1 = j then e u.1 u.2 else 0
  let B : Matrix (Fin n) (Coordinates d) ℝ :=
    of fun i v => L i v.1 * e v.1 v.2
  have hAB : A * B = blockMatrix L e := by
    ext u v
    rw [mul_apply, Finset.sum_eq_single u.1]
    · simp [A, B, blockMatrix, mul_left_comm, mul_assoc]
    · intro j _ hj
      simp [A, Ne.symm hj]
    · simp
  have hBA : B * A = L * diagonal (fun j => ∑ k, e j k ^ 2) := by
    ext i j
    rw [mul_apply, Fintype.sum_sigma, mul_diagonal]
    rw [Finset.sum_eq_single j]
    · simp [A, B, Finset.mul_sum, pow_two, mul_assoc]
    · intro v _ hv
      simp [A, hv]
    · simp
  simpa [Coordinates, Fintype.card_sigma, hAB, hBA] using charpoly_mul_comm' A B
