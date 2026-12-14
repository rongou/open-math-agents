import OMAStatements.S_oeis_a024469
import Mathlib

open Finset PowerSeries OMA.S_oeis_a024469

theorem OMA.solution : type_of% @OMA.S_oeis_a024469.main := by
  have R (n m : ℕ) (hm : m ≤ n + 1) : weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
    simp only [weightedSum, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [show n + 2 - k = n - k + 2 by omega, show n + 1 - k = n - k + 1 by omega, lucas, mul_add]
  have E (n) : a (2 * n + 2) - a (2 * n + 1) - a (2 * n) = lucas (n + 1) * lucas n := by
    have := R (2 * n) n (by omega)
    simp only [a, show (2 * n + 2 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1) / 2 = n by omega]
    simp only [weightedSum, sum_range_succ] at this ⊢
    rw [this, show 2 * n + 2 - n = n + 2 by omega, show 2 * n + 1 - n = n + 1 by omega, lucas]
    ring
  have O (n) : a (2 * n + 3) - a (2 * n + 2) - a (2 * n + 1) = lucas (n + 2) * lucas (n + 2) := by
    have := R (2 * n + 1) (n + 1) (by omega)
    simp only [a, show (2 * n + 3 + 1) / 2 = n + 2 by omega, show (2 * n + 2 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega]
    simp only [weightedSum, sum_range_succ] at this ⊢
    rw [show 2 * n + 3 = 2 * n + 1 + 2 by omega, this, show 2 * n + 1 + 2 - (n + 1) = n + 2 by omega]
    ring
  have r (k : ℕ) : a (k + 8) = a (k + 7) + 3 * a (k + 6) - 2 * a (k + 5) - 2 * a (k + 3) - 3 * a (k + 2) + a (k + 1) + a k := by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have := E (j + 3); have := E (j + 2); have := E (j + 1); have := E j
      simp only [lucas, mul_add, Nat.add_assoc] at *
      linarith
    · have := O (j + 3); have := O (j + 2); have := O (j + 1); have := O j
      simp only [lucas, mul_add, Nat.add_assoc] at *
      linarith
  simp only [map_ofNat]
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp [coeff_X_pow, coeff_X,
    ← map_ofNat C, coeff_mul_C, coeff_X_pow_mul', -eq_intCast, r] <;>
    first | ring1 | norm_num [a, weightedSum, lucas, sum_range_succ]
