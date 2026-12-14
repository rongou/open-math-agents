import OMAReductions.R_oeis_a269657_R1
import Mathlib

-- Credit: @eltociear
-- The only possible repeated adjacent pair x, x+1 in a length-4 array is at positions 0 and 2, i.e.
-- the array is (x, x+1, x, x+1) with x < n; so a(n) = (n+1)^4 - n. Multiplying the generating series
-- by (1-X)^5 = 1 - 5X + 10X^2 - 10X^3 + 5X^4 - X^5, coefficients 0..4 are checked directly and every
-- coefficient k >= 5 is the fifth finite difference of a quartic polynomial, hence 0.

namespace EltQ_oeis_a269657_R1_H1

open OMA.S_oeis_a269657

def f (n : ℕ) (x : Fin n) : Fin 4 → Fin (n + 1) :=
  fun i => if (i : ℕ) % 2 = 0 then x.castSucc else x.succ

theorem rep_iff (n : ℕ) (v : Fin 4 → Fin (n + 1)) :
    repeated (fun i => (v i : ℕ)) ↔ ∃ x : Fin n, f n x = v := by
  constructor
  · rintro ⟨i, j, hij, h1, h2, h3⟩
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij h1 h2 h3 ⊢
    all_goals first
      | omega
      | (refine ⟨⟨v 0, by have := (v 1).isLt; omega⟩, ?_⟩
         funext k; fin_cases k <;> simp [f, Fin.ext_iff] <;> omega)
  · rintro ⟨x, rfl⟩
    refine ⟨0, 2, by decide, ?_, ?_, ?_⟩ <;> simp [f]

theorem a_eq (n : ℕ) : a n = (n + 1) ^ 4 - n := by
  unfold a
  have hR : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))) =
      Finset.univ.image (f n) := by
    ext v; simp [rep_iff]
  have hinj : Function.Injective (f n) := by
    intro x y h
    have := congrFun h 0
    simpa [f] using this
  have hc : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))).card = n := by
    rw [hR, Finset.card_image_of_injective _ hinj]; simp
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4 → Fin (n + 1))))
    (fun v => repeated (fun i => (v i : ℕ)))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
  omega

theorem a_int (k : ℕ) : (a k : ℤ) = ((k : ℤ) + 1) ^ 4 - k := by
  rw [a_eq]
  have : k ≤ (k + 1) ^ 4 := le_trans (Nat.le_succ k) (Nat.le_self_pow (by norm_num) (k + 1))
  push_cast [this]; ring

open PowerSeries in
theorem H1p : mk (fun n => (a n : ℤ)) * (1 - X) ^ 5 =
    (1 + 10 * X + 14 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℤ) := by
  have e : (1 - X : PowerSeries ℤ) ^ 5 = C 1 * X ^ 0 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3
      + C 5 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, one_mul, mul_one]; ring
  have r : (1 + 10 * X + 14 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℤ) =
      C 1 * X ^ 0 + C 10 * X ^ 1 + C 14 * X ^ 2 - C 2 * X ^ 3 + C 1 * X ^ 4 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, one_mul, mul_one]
  rw [e, r]
  ext k
  simp only [mul_sub, mul_add, ← mul_assoc, map_sub, map_add, coeff_mul_X_pow', coeff_mul_C,
    coeff_mk]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with h|h|h|h|h|h
  all_goals try (subst h; simp only [coeff_C, a_int]; norm_num)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    have e5 : m + 5 - 5 = m := by omega
    simp only [e1, e2, e3, e4, e5, Nat.sub_zero, coeff_C, a_int]
    simp only [show (0:ℕ) ≤ m + 5 from by omega, show 1 ≤ m + 5 from by omega, show 2 ≤ m + 5 from by omega,
      show 3 ≤ m + 5 from by omega, show 4 ≤ m + 5 from by omega, show 5 ≤ m + 5 from le_add_self,
      if_true, show m + 4 ≠ 0 from by omega, show m + 3 ≠ 0 from by omega, show m + 2 ≠ 0 from by omega,
      show m + 1 ≠ 0 from by omega, show m + 5 ≠ 0 from by omega, if_false]
    push_cast; ring

end EltQ_oeis_a269657_R1_H1

theorem OMA.solution : OMA.R_oeis_a269657_R1.H1 := EltQ_oeis_a269657_R1_H1.H1p
