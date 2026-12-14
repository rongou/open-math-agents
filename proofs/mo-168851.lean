import OMAStatements.S_mo_168851
import Mathlib

/-! Proof of the Vandermonde identity. By multilinearity of the determinant in the rows, the right side is
the determinant of the matrix whose `(i, j)` entry is `p_j (x_i)` with
`p_j(y) = (X - y) y^j + y (y - t)^j`. The `y^(j+1)` terms cancel, so `p_j(y) = (X - j t) y^j + lower terms`
(binomial expansion). Hence this matrix is the Vandermonde matrix times an upper triangular coefficient
matrix with diagonal `X - j t`, and its determinant is `prod_j (X - j t) * V x`. -/


namespace OMA.Helpers
open OMA.S_mo_168851

open Finset Matrix

variable {R : Type} [CommRing R]

/-- coefficient of `y^m` in `p_j(y) = (X - y) y^j + y (y - t)^j` -/
def cf168851 (X t : R) (m j : ℕ) : R :=
  (if m = j then X else 0) +
    (if 1 ≤ m ∧ m ≤ j then (j.choose (m - 1) : R) * (-t) ^ (j - (m - 1)) else 0)

theorem expand168851 (X t y : R) (n j : ℕ) (hj : j ≤ n) :
    (X - y) * y ^ j + y * (y - t) ^ j = ∑ m ∈ range (n + 1), y ^ m * cf168851 X t m j := by
  simp only [cf168851, mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [sum_ite_eq' (range (n + 1)) j (fun m => y ^ m * X), if_pos (mem_range.mpr (by omega))]
  rw [sum_range_succ']
  simp only [show ¬ (1 ≤ 0 ∧ 0 ≤ j) by omega, if_false, add_zero]
  have h2 : ∀ k ∈ range n, (if 1 ≤ k + 1 ∧ k + 1 ≤ j then y ^ (k + 1) *
      ((j.choose (k + 1 - 1) : R) * (-t) ^ (j - (k + 1 - 1))) else 0) =
      if k < j then y ^ (k + 1) * ((j.choose k : R) * (-t) ^ (j - k)) else 0 := by
    intro k _
    by_cases hk : k < j
    · rw [if_pos (by omega), if_pos hk, Nat.add_sub_cancel]
    · rw [if_neg (by omega), if_neg hk]
  rw [sum_congr rfl h2, ← sum_filter]
  have hf : (range n).filter (fun k => k < j) = range j := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hf]
  rw [sub_eq_add_neg y t, add_pow, mul_sum, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
  have h3 : ∀ k ∈ range j, y * (y ^ k * (-t) ^ (j - k) * (j.choose k : R)) =
      y ^ (k + 1) * ((j.choose k : R) * (-t) ^ (j - k)) := by
    intro k _; ring
  rw [sum_congr rfl h3]
  ring

open Finset Matrix
variable {R : Type} [CommRing R]

theorem stepA168851 (n : ℕ) (X t : R) (x : Fin (n + 1) → R) :
    ∑ b : Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1), (if b i then x i else X - x i)) *
          V (fun i => if b i then x i - t else x i) =
      det (of fun i j : Fin (n + 1) => (X - x i) * x i ^ (j : ℕ) + x i * (x i - t) ^ (j : ℕ)) := by
  have hrow : (of fun i j : Fin (n + 1) => (X - x i) * x i ^ (j : ℕ) + x i * (x i - t) ^ (j : ℕ)) =
      of (fun i => ∑ c : Bool, (if c then x i else X - x i) •
        (fun j : Fin (n + 1) => (if c then x i - t else x i) ^ (j : ℕ))) := by
    funext i j
    simp [add_comm]
  have hdet : ∀ f : Fin (n + 1) → Fin (n + 1) → R, det (of f) = detRowAlternating f := fun _ => rfl
  have hm := (detRowAlternating (R := R) (n := Fin (n + 1))).toMultilinearMap.map_sum
    (fun (i : Fin (n + 1)) (c : Bool) => (if c then x i else X - x i) •
      (fun j : Fin (n + 1) => (if c then x i - t else x i) ^ (j : ℕ)))
  rw [AlternatingMap.coe_multilinearMap] at hm
  rw [hrow, hdet, hm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [(detRowAlternating (R := R) (n := Fin (n + 1))).map_smul_univ, smul_eq_mul]
  congr 1
  rw [V, ← det_vandermonde]
  rfl

theorem stepB168851 (n : ℕ) (X t : R) (x : Fin (n + 1) → R) :
    (of fun i j : Fin (n + 1) => (X - x i) * x i ^ (j : ℕ) + x i * (x i - t) ^ (j : ℕ)) =
      vandermonde x * of (fun m j : Fin (n + 1) => cf168851 X t m j) := by
  ext i j
  rw [mul_apply, of_apply, expand168851 X t (x i) n j (by omega)]
  rw [← Fin.sum_univ_eq_sum_range (fun m => x i ^ m * cf168851 X t m j)]
  rfl

theorem stepC168851 (n : ℕ) (X t : R) :
    det (of (fun m j : Fin (n + 1) => cf168851 X t m j)) = ∏ i : Fin (n + 1), (X - (i.val : R) * t) := by
  rw [det_of_isUpperTriangular]
  · refine prod_congr rfl (fun j _ => ?_)
    simp only [of_apply, cf168851, if_true]
    by_cases hj : 1 ≤ j.val
    · rw [if_pos ⟨hj, le_refl _⟩, show j.val - (j.val - 1) = 1 by omega,
        Nat.choose_symm (by omega : 1 ≤ j.val), Nat.choose_one_right]
      ring
    · rw [if_neg (by omega), show j.val = 0 by omega]
      simp
  · intro m j hjm
    simp only [of_apply, cf168851]
    have hjm' : j.val < m.val := hjm
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem main168851 (n : ℕ) (X t : R) (x : Fin (n + 1) → R) :
    (∏ i : Fin (n + 1), (X - (i.val : R) * t)) * V x =
      ∑ b : Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1), (if b i then x i else X - x i)) *
          V (fun i => if b i then x i - t else x i) := by
  rw [stepA168851, stepB168851, det_mul, stepC168851, det_vandermonde, V, mul_comm]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_168851.main := by
  intro R _ n X t x
  exact OMA.Helpers.main168851 n X t x
