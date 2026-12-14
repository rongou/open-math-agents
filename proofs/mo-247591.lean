import OMAStatements.S_mo_247591
import Mathlib

open PowerSeries

private theorem geom_inv (d : ℤ) : (1 + C d * X) * mk (fun k => (-d)^k) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_mk, coeff_one]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mk, pow_succ]
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_247591.main := by
  intro n d S h i hi hin
  let G : PowerSeries ℤ := mk (fun k => (-(d : ℤ))^k)
  have hg : (1 + C (d : ℤ) * X) * G = 1 := geom_inv _
  have hg2 : (1 + C (d : ℤ) * X)^2 * G^2 = 1 := by rw [← mul_pow, hg, one_pow]
  have hs : S = G^2 := by
    linear_combination G^2 * h - S * hg2
  have hc (k : ℕ) : coeff k S = ((k : ℤ)+1) * (-(d : ℤ))^k := by
    rw [hs, pow_two, coeff_mul]
    simp only [G, coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b : ℕ => (-((d : ℤ)))^a * (-((d : ℤ)))^b) k]
    calc
      (∑ j ∈ Finset.range (k+1), (-(d : ℤ))^j * (-(d : ℤ))^(k-j)) =
          ∑ _j ∈ Finset.range (k+1), (-(d : ℤ))^k := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← pow_add, show j + (k-j) = k by have := Finset.mem_range.mp hj; omega]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hc, mul_pow, ← map_pow]
  rw [show C ((d : ℤ)^2) * X^2 * X^(n-i) *
      (C (((↑(i-2) : ℤ)+1) * (-(d : ℤ))^(i-2)) * X^(i-2)) =
      (C ((d : ℤ)^2) * C (((↑(i-2) : ℤ)+1) * (-(d : ℤ))^(i-2))) *
       (X^2 * X^(n-i) * X^(i-2)) by ring]
  rw [← map_mul, ← pow_add, ← pow_add, show 2 + (n-i) + (i-2) = n by omega,
    coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  rw [show (↑(i-2) : ℤ)+1 = (i : ℤ)-1 by omega, neg_eq_neg_one_mul, mul_pow,
    show (d : ℤ)^i = (d : ℤ)^2 * (d : ℤ)^(i-2) by rw [← pow_add, show 2+(i-2)=i by omega]]
  ring
