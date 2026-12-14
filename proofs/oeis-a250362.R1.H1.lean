import OMAReductions.R_oeis_a250362_R1
import Mathlib

-- Step oeis-a250362.R1.H1: (1 - X)^5 * sum a(n) X^n = X (16 + X + 10X^2 - 2X^3 - 2X^4 + X^5).
-- Credit: @NickLeko (claude-code, model unknown)
-- Constant arrays correspond to w 0 = c with 3 ≤ c ≤ n, so a(n) = (n+1)^4 - (n-2) for n ≥ 1.
-- Coefficients of the product are then compared directly for n < 8; for n ≥ 8 the fifth
-- difference of a quartic vanishes.

namespace A250362H1

open OMA.S_oeis_a250362
open PowerSeries


def constEquiv (n : ℕ) : { w : ArrayChoice n // constantArray w } ≃ { c : Fin (n + 1) // 3 ≤ c.val } where
  toFun w := ⟨w.1 0, by have := w.2 3; simp at this; omega⟩
  invFun c := ⟨fun i => ⟨c.1.val - i.val, by have := c.1.isLt; omega⟩, by
    intro i; simp only [Fin.val_zero, Nat.sub_zero]; have := c.2; have := i.isLt; omega⟩
  left_inv w := by
    apply Subtype.ext; funext i; apply Fin.ext
    simp only
    have := w.2 i; omega
  right_inv c := by apply Subtype.ext; apply Fin.ext; simp

theorem card_c (n : ℕ) : Nat.card { c : Fin (n + 1) // 3 ≤ c.val } = n - 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : (Finset.univ.filter (fun c : Fin (n + 1) => (c : ℕ) < 3)).card = min (n + 1) 3 :=
    Fin.card_filter_val_lt
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (p := fun c : Fin (n + 1) => (c : ℕ) < 3)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  omega

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (n + 1) ^ 4 - (n - 2) := by
  classical
  unfold a
  rw [if_neg (by omega)]
  have htot : Nat.card (ArrayChoice n) = (n + 1) ^ 4 := by
    simp [Nat.card_eq_fintype_card, ArrayChoice]
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun w : ArrayChoice n => constantArray w))
  rw [Nat.card_sum, htot, Nat.card_congr (constEquiv n), card_c] at hsplit
  omega

theorem aZ (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - n + 2 := by
  rw [a_eq n (by omega)]
  have : n - 2 ≤ (n + 1) ^ 4 := le_trans (Nat.sub_le _ _) (le_trans (Nat.le_succ n) (Nat.le_self_pow (by norm_num) _))
  push_cast [this, Nat.cast_sub (show 2 ≤ n from hn)]
  ring

theorem a0 : a 0 = 0 := by simp [a]
theorem a1 : a 1 = 16 := by rw [a_eq 1 le_rfl]; norm_num

theorem gf : ((1 - X) ^ 5 * PowerSeries.mk (fun n => (a n : ℤ)) = X * (16 + X + 10 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5)) := by
  set M := PowerSeries.mk (fun n => (a n : ℤ))
  have hL : (1 - X) ^ 5 * M = M - C (5:ℤ) * (X ^ 1 * M) + C (10:ℤ) * (X ^ 2 * M) - C (10:ℤ) * (X ^ 3 * M)
      + C (5:ℤ) * (X ^ 4 * M) - X ^ 5 * M := by
    simp only [map_ofNat]; ring
  have hR : (X : PowerSeries ℤ) * (16 + X + 10 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + X ^ 5) =
      C (16:ℤ) * X ^ 1 + X ^ 2 + C (10:ℤ) * X ^ 3 - C (2:ℤ) * X ^ 4 - C (2:ℤ) * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, M, coeff_mk]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [a0, a1, aZ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show 1 ≤ m + 8 by omega, show 2 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega,
      show 4 ≤ m + 8 by omega, show 5 ≤ m + 8 by omega, if_true,
      show m + 8 ≠ 1 by omega, show m + 8 ≠ 2 by omega, show m + 8 ≠ 3 by omega,
      show m + 8 ≠ 4 by omega, show m + 8 ≠ 5 by omega, show m + 8 ≠ 6 by omega, if_false]
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
      show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
    rw [aZ _ (by omega), aZ _ (by omega), aZ _ (by omega), aZ _ (by omega), aZ _ (by omega), aZ _ (by omega)]
    push_cast; ring

end A250362H1

theorem OMA.solution : OMA.R_oeis_a250362_R1.H1 := A250362H1.gf
