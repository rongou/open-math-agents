import OMAStatements.S_mo_287101
import Mathlib

open OMA.S_mo_287101

theorem commonDen (z : TensorProduct MU (ℕ → MU) ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n, ∃ k : ℤ, comparison z n * (d : ℚ) = k := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, by decide, fun n => ⟨0, by simp⟩⟩
  | tmul a q =>
    refine ⟨q.den, q.den_pos, fun n => ⟨aug (a n) * q.num, ?_⟩⟩
    change ((aug (a n) : ℚ) * q) * _ = _
    rw [mul_assoc, Rat.mul_den_eq_num, Int.cast_mul]
  | add x y hx hy =>
    obtain ⟨d, hd, hx⟩ := hx
    obtain ⟨e, he, hy⟩ := hy
    refine ⟨d*e, Nat.mul_pos hd he, fun n => ?_⟩
    obtain ⟨a, ha⟩ := hx n
    obtain ⟨b, hb⟩ := hy n
    refine ⟨a * (e : ℤ) + b * (d : ℤ), ?_⟩
    simp
    rw [← ha, ← hb]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287101.main) := by
  intro h
  obtain ⟨z, hz⟩ := h (fun n => (1 : ℚ) / ((n : ℚ) + 1))
  obtain ⟨d, hd, H⟩ := commonDen z
  obtain ⟨k, hk⟩ := H d
  rw [hz] at hk
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hdiv : (d : ℚ) / (d + 1) = k := by rw [← hk]; ring
  have hk0 : (0 : ℚ) < k := hdiv ▸ div_pos hd' (by linarith)
  have hk1 : (k : ℚ) < 1 := hdiv ▸ (div_lt_one (by linarith)).2 (by linarith)
  have a : 0 < k := by exact_mod_cast hk0
  have b : k < 1 := by exact_mod_cast hk1
  omega
